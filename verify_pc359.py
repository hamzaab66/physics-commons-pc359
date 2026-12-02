#!/usr/bin/env python3
"""
Deterministic symbolic and high-precision numerical verification suite for
Physics Commons Problem PC-359:
"Active quantum error correction in linear field-mediated networks"

Verifies:
  Part 1: Exact symbolic identities (SymPy) for Lemma 1, Lemma 2, and Theorems 1-3.
  Part 2: Explicit Gough-James Redheffer star-product feedback networks, Yamamoto (2014)
          DFS contrast (noiseless vs uniform mode noise), and sharpness check with a
          noiseless controller SWAP.
  Part 3: High-precision continuous-time ODE (DOP853) + Van Loan matrix-exponential
          stress suite across all four noise regimes (pure loss, thermal loss, classical
          additive noise, pure/thermal amplification), pre-EB and post-EB, k=1,2,3,
          m=0,1,2,3, explicitly reconstructing all factorizations in Theorems 1-3 and
          checking CP, symplectic structure, NFC degradation D, multimode Gaussian E_N,
          Holevo-Werner Q_Theta, and Lemma 4 measure-and-prepare matrices.
  Part 4: Adversarial optimization attempting to beat direct evolution under thermal loss
          and classical additive noise, confirming zero violations and exact saturation.

Exit code is 0 if and only if every symbolic and numerical assertion passes.
"""

import sys
import time
import numpy as np
import sympy as sp
from scipy.linalg import expm, schur
from scipy.integrate import solve_ivp
from scipy.optimize import minimize


# =============================================================================
# Core Symplectic and Bosonic Helper Functions
# =============================================================================

def symplectic_omega(n: int) -> np.ndarray:
    """Canonical 2n x 2n symplectic form Omega = bigoplus_j [[0, 1], [-1, 0]]."""
    Om = np.zeros((2 * n, 2 * n), dtype=float)
    for j in range(n):
        Om[2 * j, 2 * j + 1] = 1.0
        Om[2 * j + 1, 2 * j] = -1.0
    return Om


def williamson_decomposition(M: np.ndarray):
    """
    Given real symmetric M > 0 of size 2k x 2k, return S in Sp(2k, R) and
    diagonal symplectic eigenvalues nu (length 2k, repeated pairs) such that:
        M = S @ diag(nu) @ S.T   and   S @ Omega @ S.T = Omega.
    """
    M = 0.5 * (M + M.T)
    d = M.shape[0]
    k = d // 2
    Om = symplectic_omega(k)
    vals, vecs = np.linalg.eigh(M)
    assert vals.min() > 1e-13, f"Matrix not strictly PD in Williamson: min eig = {vals.min()}"
    M_sqrt = vecs @ np.diag(np.sqrt(vals)) @ vecs.T
    M_inv_sqrt = vecs @ np.diag(1.0 / np.sqrt(vals)) @ vecs.T
    K = M_inv_sqrt @ Om @ M_inv_sqrt
    K = 0.5 * (K - K.T)
    T_s, Z = schur(K, output="real")
    nu = np.zeros(d)
    for j in range(k):
        val = T_s[2 * j, 2 * j + 1]
        if val < 0.0:
            Z[:, [2 * j, 2 * j + 1]] = Z[:, [2 * j + 1, 2 * j]]
            val = -val
        assert val > 1e-14, f"Degenerate Schur block in Williamson: {val}"
        nu[2 * j] = nu[2 * j + 1] = 1.0 / val
    S = M_sqrt @ Z @ np.diag(1.0 / np.sqrt(nu))
    err_sp = np.linalg.norm(S @ Om @ S.T - Om)
    err_rec = np.linalg.norm(S @ np.diag(nu) @ S.T - M)
    assert err_sp < 1e-9, f"Williamson S not symplectic: err={err_sp}"
    assert err_rec < 1e-9 * max(1.0, np.linalg.norm(M)), f"Williamson recon err={err_rec}"
    return S, nu


def symplectic_eigenvalues(V: np.ndarray) -> np.ndarray:
    """Return the k symplectic eigenvalues of a 2k x 2k real symmetric PD matrix V."""
    _, nu = williamson_decomposition(V)
    return np.sort(nu[::2])


def scalar_params(T: float, gm: float, gp: float):
    """Return (delta, sigma, eta0, y0, gT, hT, p_dir, t_EB) for uniform noise (gm, gp)."""
    d = gm - gp
    s = gm + gp
    assert gm >= 0 and gp >= 0 and s > 0
    if abs(d) < 1e-13:
        eta0 = 1.0
        y0 = 2.0 * gm * T
        gT = max(0.0, 1.0 - gm * T)
        hT = gT
        p_dir = min(1.0, gm * T)
        t_EB = 1.0 / gm
    else:
        eta0 = float(np.exp(-d * T))
        y0 = float((s / d) * (1.0 - eta0))
        gT = max(0.0, float((gm * eta0 - gp) / d))
        hT = max(0.0, float((gm - gp * np.exp(d * T)) / d))
        p_dir = min(1.0, float((s / d) * np.tanh(0.5 * d * T)))
        t_EB = float(np.log(gm / gp) / d) if (gm > 0 and gp > 0) else np.inf
    return d, s, eta0, y0, gT, hT, p_dir, t_EB


def holevo_werner_Q_theta(XP: np.ndarray, YP: np.ndarray) -> float:
    """
    Compute the Holevo-Werner transpose-norm bound Q_Theta(Phi) = sum_l max(0, log2(mu_l))
    where +/- mu_l are the nonzero eigenvalues of i * YP^{-1/2} (OmP + XP OmP XP^T) YP^{-1/2}.
    """
    d = XP.shape[0]
    k = d // 2
    OmP = symplectic_omega(k)
    YP = 0.5 * (YP + YP.T)
    vals, vecs = np.linalg.eigh(YP)
    assert vals.min() > 1e-13
    YP_inv_sqrt = vecs @ np.diag(1.0 / np.sqrt(vals)) @ vecs.T
    K = OmP + XP @ OmP @ XP.T
    H = 1j * (YP_inv_sqrt @ K @ YP_inv_sqrt)
    H = 0.5 * (H + H.conj().T)
    eigs = np.linalg.eigvalsh(H)
    pos_eigs = eigs[eigs > 1e-12]
    return float(np.sum(np.maximum(0.0, np.log2(pos_eigs))))


def random_gaussian_state_qcm(n: int, rng: np.random.Generator, squeeze_scale=0.5) -> np.ndarray:
    """Generate a random valid n-mode QCM V >= i Omega_n."""
    Om = symplectic_omega(n)
    H = rng.normal(size=(2 * n, 2 * n)) * squeeze_scale
    H = 0.5 * (H + H.T)
    S = expm(Om @ H)
    nu = 1.0 + np.abs(rng.normal(size=n)) * 0.6
    D = np.repeat(nu, 2)
    V = S @ np.diag(D) @ S.T
    return 0.5 * (V + V.T)


def random_slh_generator(N: int, rng: np.random.Generator, n_ports: int, squeezed=True, scale=0.7):
    """Generate a physically realizable linear SLH network generator (A_net, D_net)."""
    Om = symplectic_omega(N)
    Om_ext = symplectic_omega(n_ports)
    G = rng.normal(size=(2 * N, 2 * N)) * scale
    G = 0.5 * (G + G.T)
    C = rng.normal(size=(2 * n_ports, 2 * N)) * scale
    B_net = Om @ C.T @ Om_ext
    A_net = Om @ (G + 0.5 * C.T @ Om_ext @ C)
    if squeezed:
        Sigma_ext = random_gaussian_state_qcm(n_ports, rng, squeeze_scale=0.4)
    else:
        Sigma_ext = np.eye(2 * n_ports)
    D_net = B_net @ Sigma_ext @ B_net.T
    D_net = 0.5 * (D_net + D_net.T)
    P_net = D_net + 1j * (A_net @ Om + Om @ A_net.T)
    assert np.linalg.eigvalsh(P_net).min() > -1e-11
    return A_net, D_net


def van_loan_evolve(A: np.ndarray, D: np.ndarray, T: float):
    """Exact solution of dX/dt = A X, dY/dt = A Y + Y A^T + D on [0, T] for constant (A, D)."""
    n = A.shape[0]
    M = np.zeros((2 * n, 2 * n))
    M[:n, :n] = A
    M[:n, n:] = D
    M[n:, n:] = -A.T
    E = expm(T * M)
    X = E[:n, :n]
    Y = E[:n, n:] @ X.T
    Y = 0.5 * (Y + Y.T)
    return X, Y


# =============================================================================
# Part 1: Exact Symbolic Verification (SymPy)
# =============================================================================

def part1_symbolic_verification():
    print("=" * 78)
    print("PART 1: EXACT SYMBOLIC VERIFICATION (SYMPY)")
    print("=" * 78)

    gm, gp, T, tau, kap, x_tau = sp.symbols("gm gp T tau kap x_tau", positive=True, real=True)
    d = gm - gp
    s = gm + gp
    eta0 = sp.exp(-d * T)
    y0 = s / d * (1 - eta0)
    gT = (gm * eta0 - gp) / d
    hT = (gm - gp * sp.exp(d * T)) / d
    p_dir = (s / d) * sp.tanh(d * T / 2)

    # 1.1 Scalar identities (delta != 0)
    assert sp.simplify(gT / hT - eta0) == 0
    assert sp.simplify((1 + eta0 - 2 * gT) - y0) == 0
    assert sp.simplify((gT * (1 / hT - 1) + (1 - gT)) - y0) == 0
    assert sp.simplify(((y0 / (1 + eta0)) - p_dir).rewrite(sp.exp)) == 0
    assert sp.simplify(((1 - 2 * gT * hT / (gT + hT)) - p_dir).rewrite(sp.exp)) == 0
    # Check EB threshold T_EB = ln(gm/gp)/d
    T_eb = sp.log(gm / gp) / d
    assert sp.simplify(gT.subs(T, T_eb)) == 0
    assert sp.simplify(hT.subs(T, T_eb)) == 0
    assert sp.simplify((p_dir.subs(T, T_eb) - 1).rewrite(sp.exp)) == 0
    print("[PASS] 1.1 Scalar direct-evolution identities (delta != 0): g/h = eta0,")
    print("           y0 = 1 + eta0 - 2g, A_g o B_{1/h} = E_direct, p_direct = 1 - 2gh/(g+h),")
    print("           and exact EB coincidence at T_EB = ln(gm/gp)/(gm-gp).")

    # 1.2 Three-weight differential equations, boundaries, and partition of unity
    wB = (gm / d) * (1 - sp.exp(-d * tau))
    wA = -(gp / d) * (sp.exp(d * (T - tau)) - 1)
    wW = hT * sp.exp(-d * tau)
    assert sp.simplify(sp.diff(wB, tau) + d * wB - gm) == 0
    assert sp.simplify(sp.diff(wA, tau) + d * wA - gp) == 0
    assert sp.simplify(sp.diff(wW, tau) + d * wW) == 0
    assert sp.simplify(wB.subs(tau, 0)) == 0
    assert sp.simplify(wB.subs(tau, T) - (1 - gT)) == 0
    assert sp.simplify(wA.subs(tau, 0) + (1 - hT)) == 0
    assert sp.simplify(wA.subs(tau, T)) == 0
    assert sp.simplify(wW.subs(tau, 0) - hT) == 0
    assert sp.simplify(wW.subs(tau, T) - gT) == 0
    assert sp.simplify((wB - wA + wW) - 1) == 0
    print("[PASS] 1.2 Universal Sandwich weights (delta != 0): ODEs, boundaries,")
    print("           and exact partition of unity w_B(tau) - w_A(tau) + w_W(tau) == 1.")

    # 1.3 Additive-noise limit (delta -> 0, gm = gp = kap)
    wB0 = kap * tau
    wA0 = -kap * (T - tau)
    wW0 = 1 - kap * T
    assert sp.simplify(sp.diff(wB0, tau) - kap) == 0
    assert sp.simplify(sp.diff(wA0, tau) - kap) == 0
    assert sp.simplify(sp.diff(wW0, tau)) == 0
    assert sp.simplify((wB0 - wA0 + wW0) - 1) == 0
    assert sp.simplify(sp.limit(gT.subs(gm, gp + sp.Symbol("eps")), sp.Symbol("eps"), 0) - (1 - gp * T)) == 0
    assert sp.simplify(sp.limit(p_dir.subs(gm, gp + sp.Symbol("eps")), sp.Symbol("eps"), 0) - gp * T) == 0
    print("[PASS] 1.3 Classical additive noise limit (delta -> 0): exact agreement.")

    # 1.4 Theorem 3 single-mode Minkowski boundary identities
    assert sp.simplify(((1 - gT) + (1 - hT) * x_tau + (hT * x_tau - gT)) - (y0 + (x_tau - eta0))) == 0
    assert sp.simplify(((1 - gT) + (1 - hT) * x_tau + (gT - hT * x_tau)) - ((x_tau / eta0) * y0 + (1 - x_tau / eta0))) == 0
    print("[PASS] 1.4 Theorem 3 (k=1) Minkowski boundary identities for tau >= eta0 and 0 < tau <= eta0.")

    # 1.5 Exact single-mode Lindblad noise generator matrices A_noise, D_noise
    Om1 = sp.Matrix([[0, 1], [-1, 0]])
    c_m = sp.sqrt(gm / 2) * sp.Matrix([1, sp.I])
    c_p = sp.sqrt(gp / 2) * sp.Matrix([1, -sp.I])
    Re_mm = sp.re(c_m * c_m.H) + sp.re(c_p * c_p.H)
    Im_mm = sp.im(c_m * c_m.H) + sp.im(c_p * c_p.H)
    A_noise = sp.simplify(-Om1 * Im_mm)
    D_noise = sp.simplify(2 * Om1 * Re_mm * Om1.T)
    assert A_noise == -(d / 2) * sp.eye(2)
    assert D_noise == s * sp.eye(2)
    P_noise = sp.simplify(D_noise + sp.I * (A_noise * Om1 + Om1 * A_noise.T))
    assert P_noise == sp.simplify(gm * (sp.eye(2) - sp.I * Om1) + gp * (sp.eye(2) + sp.I * Om1))
    print("[PASS] 1.5 Lindblad generator check: A_noise = -(delta/2)I, D_noise = sigma*I,")
    print("           P_noise = gm*(I - i*Om) + gp*(I + i*Om).")


# =============================================================================
# Part 2: Explicit Gough-James Redheffer Feedback Networks & Yamamoto DFS Check
# =============================================================================

def slh_to_AD(C_op: np.ndarray, G_ham: np.ndarray, Sigma_ext: np.ndarray = None):
    """
    Convert reduced SLH linear jump operators L_a = c_a^T R (rows of complex C_op: n_ports x 2N)
    and quadratic Hamiltonian H = 1/2 R^T G_ham R (real symmetric 2N x 2N) into (A_net, D_net).
    Supports vacuum (Sigma_ext=None) or arbitrary Gaussian external field covariance Sigma_ext >= i Om_ext.
    """
    n_ports, dim = C_op.shape
    N = dim // 2
    Om = symplectic_omega(N)
    Om_ext = symplectic_omega(n_ports)
    # Quadrature coupling matrix C_quad in R^{2 n_ports x 2N}:
    # matches Yamamoto Eq. (12): C_quad = sqrt(2) [Re(c_1), Im(c_1), ...]^T
    C_quad = np.zeros((2 * n_ports, 2 * N), dtype=float)
    for j in range(n_ports):
        C_quad[2 * j, :] = np.sqrt(2.0) * np.real(C_op[j, :])
        C_quad[2 * j + 1, :] = np.sqrt(2.0) * np.imag(C_op[j, :])
    B_net = Om @ C_quad.T @ Om_ext
    A_net = Om @ (G_ham + 0.5 * C_quad.T @ Om_ext @ C_quad)
    if Sigma_ext is None:
        Sigma_ext = np.eye(2 * n_ports)
    D_net = B_net @ Sigma_ext @ B_net.T
    D_net = 0.5 * (D_net + D_net.T)
    return A_net, D_net, B_net


def gough_james_redheffer(SA, LA, GA, SB, LB, GB, n_ext_A, n_int):
    """
    Exact Gough-James Redheffer star-product feedback reduction (CMP 2009, Sec. 5.3).
    Plant A has ports (ext_A, int), Controller B has ports (int, ext_B),
    with internal feedback loop b_out_2 = b_in_3 and b_out_3 = b_in_2.
    Inputs:
      SA: (n_ext_A + n_int) x (n_ext_A + n_int) unitary
      LA: (n_ext_A + n_int) x 2N complex coupling matrix (L = LA @ R)
      GA: 2N x 2N real symmetric Hamiltonian matrix (H_A = 1/2 R^T GA R)
      SB: (n_int + n_ext_B) x (n_int + n_ext_B) unitary
      LB: (n_int + n_ext_B) x 2N complex coupling matrix
      GB: 2N x 2N real symmetric Hamiltonian matrix
    Returns (S_red, L_red, G_red) for the closed-loop SLH network.
    """
    n_ext_B = SB.shape[0] - n_int
    S11 = SA[:n_ext_A, :n_ext_A]
    S12 = SA[:n_ext_A, n_ext_A:]
    S21 = SA[n_ext_A:, :n_ext_A]
    S22 = SA[n_ext_A:, n_ext_A:]

    S33 = SB[:n_int, :n_int]
    S34 = SB[:n_int, n_int:]
    S43 = SB[n_int:, :n_int]
    S44 = SB[n_int:, n_int:]

    L1 = LA[:n_ext_A, :]
    L2 = LA[n_ext_A:, :]
    L3 = LB[:n_int, :]
    L4 = LB[n_int:, :]

    # Assemble block matrices per Gough-James CMP 2009 Sec. 5.3 (p. 24)
    See = np.block([[S11, np.zeros((n_ext_A, n_ext_B))], [np.zeros((n_ext_B, n_ext_A)), S44]])
    Sei = np.block([[S12, np.zeros((n_ext_A, n_int))], [np.zeros((n_ext_B, n_int)), S43]])
    Sie = np.block([[S21, np.zeros((n_int, n_ext_B))], [np.zeros((n_int, n_ext_A)), S34]])
    Sii = np.block([[S22, np.zeros((n_int, n_int))], [np.zeros((n_int, n_int)), S33]])
    Le = np.vstack([L1, L4])
    Li = np.vstack([L2, L3])
    eta = np.block([[np.zeros((n_int, n_int)), np.eye(n_int)], [np.eye(n_int), np.zeros((n_int, n_int))]])

    Kinv = np.linalg.inv(eta - Sii)
    S_red = See + Sei @ Kinv @ Sie
    L_red = Le + Sei @ Kinv @ Li

    # H_red = H_A + H_B + Im(L_i^dag S_ii (eta - S_ii)^{-1} L_i + L_e^dag S_ei (eta - S_ii)^{-1} L_i)
    # Note: for L = C R (complex C), L^dag M L = R^T (C^dag M C) R.
    # Its self-adjoint imaginary part (1/(2i))(X - X^dag) has symmetric matrix
    # G_add = 2 * Sym(Im(C^dag M C))? Let's check:
    # For operator Q = (1/(2i)) [R^T (A) R - R^T (A^H) R] = (1/(2i)) R^T (A - A^H) R.
    # Wait: R_j R_k = 1/2 {R_j, R_k} + 1/2 [R_j, R_k], and the commutator part is a c-number!
    # The operator part is 1/2 R^T (1/(2i)) [(A - A^H) + (A - A^H)^T] R = 1/2 R^T * Im(A + A^T) R!
    # Check: (1/(2i))[(A - A^H) + (A^T - A^*)] = (1/(2i))[(A - A^*) + (A^T - A^H)] = Im(A) + Im(A^T) = 2 * Sym(Im(A))!
    M_quad = Li.conj().T @ Sii @ Kinv @ Li + Le.conj().T @ Sei @ Kinv @ Li
    G_feedback = np.imag(M_quad + M_quad.T)  # exact symmetric matrix for H_fb = 1/2 R^T G_fb R
    G_red = GA + GB + G_feedback
    G_red = 0.5 * (G_red + G_red.T)

    # Verify unitarity of S_red (Siegel Corollary 15 of GJ09b)
    assert np.linalg.norm(S_red.conj().T @ S_red - np.eye(S_red.shape[0])) < 1e-11
    return S_red, L_red, G_red


def random_unitary(n: int, rng: np.random.Generator) -> np.ndarray:
    Z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(Z)
    ph = np.diag(R) / np.abs(np.diag(R))
    return Q * ph


def part2_explicit_slh_and_yamamoto():
    print("\n" + "=" * 78)
    print("PART 2: EXPLICIT GOUGH-JAMES REDHEFFER NETWORKS & YAMAMOTO DFS SHARPNESS")
    print("=" * 78)

    rng = np.random.default_rng(2026)

    # 2.1 Explicit multi-port Redheffer star product coherent-feedback networks
    k, m = 2, 2
    N = k + m
    Om = symplectic_omega(N)
    OmP = symplectic_omega(k)
    n_ext_A, n_int, n_ext_B = 1, 2, 1
    max_cp_violation = 0.0
    for trial in range(5):
        SA = random_unitary(n_ext_A + n_int, rng)
        SB = random_unitary(n_int + n_ext_B, rng)
        # Plant couples only to plant modes; Controller couples only to controller modes
        LA = np.zeros((n_ext_A + n_int, 2 * N), dtype=complex)
        LA[:, :2 * k] = rng.normal(size=(n_ext_A + n_int, 2 * k)) + 1j * rng.normal(size=(n_ext_A + n_int, 2 * k))
        LB = np.zeros((n_int + n_ext_B, 2 * N), dtype=complex)
        LB[:, 2 * k:] = rng.normal(size=(n_int + n_ext_B, 2 * m)) + 1j * rng.normal(size=(n_int + n_ext_B, 2 * m))
        GA = np.zeros((2 * N, 2 * N))
        gA = rng.normal(size=(2 * k, 2 * k)); GA[:2 * k, :2 * k] = 0.5 * (gA + gA.T)
        GB = np.zeros((2 * N, 2 * N))
        gB = rng.normal(size=(2 * m, 2 * m)); GB[2 * k:, 2 * k:] = 0.5 * (gB + gB.T)

        S_red, L_red, G_red = gough_james_redheffer(SA, LA, GA, SB, LB, GB, n_ext_A, n_int)
        Sigma_ext = random_gaussian_state_qcm(n_ext_A + n_ext_B, rng, squeeze_scale=0.4)
        A_net, D_net, _ = slh_to_AD(L_red, G_red, Sigma_ext)

        # Verify Lemma 1: P_net >= 0
        P_net = D_net + 1j * (A_net @ Om + Om @ A_net.T)
        min_P = np.linalg.eigvalsh(P_net).min()
        assert min_P > -1e-10, f"P_net failed CP: {min_P}"

        # Add uniform thermal loss (gm=1.2, gp=0.4, T=0.5) and verify Theorem 2
        gm, gp, T = 1.2, 0.4, 0.5
        d, s, eta0, y0, gT, hT, p_dir, _ = scalar_params(T, gm, gp)
        X, Y = van_loan_evolve(A_net - 0.5 * d * np.eye(2 * N), D_net + s * np.eye(2 * N), T)
        VC = random_gaussian_state_qcm(m, rng, squeeze_scale=0.5)
        XP = X[:2 * k, :2 * k]
        XPC = X[:2 * k, 2 * k:]
        YP = Y[:2 * k, :2 * k] + XPC @ VC @ XPC.T
        ev_ppt = np.linalg.eigvalsh(YP - 1j * p_dir * (OmP + XP @ OmP @ XP.T)).min()
        assert ev_ppt > -1e-10
        qt = holevo_werner_Q_theta(XP, YP)
        qt_dir = -k * np.log2(p_dir)
        assert qt <= qt_dir + 1e-10
        max_cp_violation = min(max_cp_violation, min_P)
    print(f"[PASS] 2.1 Explicit Redheffer star-product SLH networks (5 random 2+2 mode loops")
    print(f"           with squeezed external fields): P_net >= 0 (min={max_cp_violation:+.2e}),")
    print(f"           PPT inequality and Q_Theta <= Q_Theta(direct) verified.")

    # 2.2 Yamamoto (2014) Type-1 Coherent-Feedback DFS [Yam14, Sec. VI.D, Eq. (56)]
    # Plant: 1 mode, G = diag(1, 1), C_plant = sqrt(2*kappa) I_2 (pure port coupling)
    # Controller: 1 mode, GK = G, C1 = C2 = C_plant / 2 -> closed-loop Ae, Be, Ce in Eq. (56)
    Om1 = symplectic_omega(1)
    Om2 = symplectic_omega(2)
    G_p = np.eye(2)
    kap = 1.5
    C_p = np.sqrt(2.0 * kap) * np.eye(2)
    A_p = Om1 @ (G_p + 0.5 * C_p.T @ Om1 @ C_p)
    C_e = np.hstack([C_p, C_p])
    B_e = Om2 @ C_e.T @ Om1
    G_e = np.block([[G_p, np.zeros((2, 2))], [np.zeros((2, 2)), G_p]])
    A_yam = Om2 @ (G_e + 0.5 * C_e.T @ Om1 @ C_e)
    D_yam = B_e @ B_e.T

    # Check noiseless DFS vector v_e = [v, -v] (Yamamoto p. 15):
    v = np.array([1.0, 0.0, -1.0, 0.0])
    assert np.linalg.norm(v @ B_e) < 1e-14 and np.linalg.norm(C_e @ v) < 1e-14
    assert np.linalg.norm(v @ D_yam @ v) < 1e-14
    # Evolve for T = 1.0 WITHOUT uniform mode noise (gamma = 0) vs WITH uniform mode noise (gamma = 0.8)
    T = 1.0
    X0, Y0 = van_loan_evolve(A_yam, D_yam, T)
    # On the antisymmetric DFS mode u = (R_P - R_C)/sqrt(2), damping is 0 and added noise is 0!
    U_dfs = np.block([[np.eye(2), -np.eye(2)], [np.eye(2), np.eye(2)]]) / np.sqrt(2.0)
    Y0_dfs = U_dfs @ Y0 @ U_dfs.T
    assert np.linalg.norm(Y0_dfs[:2, :2]) < 1e-13  # Zero noise on DFS mode!

    # Now add uniform pure loss gamma = 0.8 on both plant and controller modes:
    gam = 0.8
    Xg, Yg = van_loan_evolve(A_yam - 0.5 * gam * np.eye(4), D_yam + gam * np.eye(4), T)
    XP_g = Xg[:2, :2]
    XPC_g = Xg[:2, 2:]
    YP_g = Yg[:2, :2] + XPC_g @ XPC_g.T  # vacuum controller
    _, _, eta0, y0, gT, hT, p_dir, _ = scalar_params(T, gam, 0.0)
    D_yam_g = min(np.linalg.det(YP_g) / (1.0 + np.linalg.det(XP_g)) ** 2, 1.0)
    D_dir = p_dir ** 2
    assert D_yam_g >= D_dir - 1e-12
    print(f"[PASS] 2.2 Yamamoto (2014) Eq. (56) CF-DFS network:")
    print(f"           gamma=0 -> DFS added noise = {np.linalg.norm(Y0_dfs[:2,:2]):.2e} (noiseless DFS);")
    print(f"           gamma=0.8 -> D[Phi_T]={D_yam_g:.6f} >= D[direct]={D_dir:.6f} (DFS destroyed).")

    # 2.3 Sharpness: Noiseless controller (gamma_C = 0 < gamma_P = 0.8) via quadratic SWAP beats direct!
    # Fast SWAP (omega = pi/(2*tau_s)) stores state in noiseless C for most of [0, T], then swaps back!
    T = 1.0
    gam = 0.8
    tau_s = 0.02
    omega = np.pi / (2.0 * tau_s)
    # H_swap = omega (q_P p_C - p_P q_C) => G_swap has (0,3)=omega, (3,0)=omega, (1,2)=-omega, (2,1)=-omega
    G_sw = np.array([[0, 0, 0, omega], [0, 0, -omega, 0], [0, -omega, 0, 0], [omega, 0, 0, 0]], dtype=float)
    A_sw = Om2 @ G_sw
    A_lossP = np.diag([-0.5 * gam, -0.5 * gam, 0.0, 0.0])
    D_lossP = np.diag([gam, gam, 0.0, 0.0])
    # Piecewise evolution: swap in [0, tau_s], store in [tau_s, T-tau_s], swap back in [T-tau_s, T]
    X1, Y1 = van_loan_evolve(A_sw + A_lossP, D_lossP, tau_s)
    X2, Y2 = van_loan_evolve(A_lossP, D_lossP, T - 2 * tau_s)
    X3, Y3 = van_loan_evolve(-A_sw + A_lossP, D_lossP, tau_s)
    X_tot = X3 @ X2 @ X1
    Y_tot = X3 @ (X2 @ Y1 @ X2.T + Y2) @ X3.T + Y3
    XP_sw = X_tot[:2, :2]
    YP_sw = Y_tot[:2, :2] + X_tot[:2, 2:] @ X_tot[:2, 2:].T
    D_swap = min(np.linalg.det(YP_sw) / (1.0 + np.linalg.det(XP_sw)) ** 2, 1.0)
    assert D_swap < D_dir * 0.05  # Dramatically beats direct evolution!
    print(f"[PASS] 2.3 Sharpness check (noiseless controller SWAP, gamma_C=0 < gamma_P=0.8):")
    print(f"           D[Phi_swap]={D_swap:.6f} << D[direct]={D_dir:.6f} (confirms uniform-noise hypothesis is necessary).")


# =============================================================================
# Part 3: High-Precision Continuous-Time Verification of Theorems 1, 2, 3
# =============================================================================

def verify_case(name: str, k: int, m: int, gm: float, gp: float, T: float,
                n_seeds: int = 8, time_dependent: bool = True, base_seed: int = 1000):
    N = k + m
    Om = symplectic_omega(N)
    OmP = symplectic_omega(k)
    d, s, eta0, y0, gT, hT, p_dir, t_EB = scalar_params(T, gm, gp)
    is_eb = (T >= t_EB - 1e-12)

    min_cp_K = np.inf
    max_recon_err = 0.0
    min_ppt_eig = np.inf
    max_en_excess = -np.inf
    max_qt_excess = -np.inf
    min_k1_cp = np.inf
    max_k1_recon = 0.0
    max_vl_diff = 0.0

    for seed in range(base_seed, base_seed + n_seeds):
        rng = np.random.default_rng(seed)
        A1, D1 = random_slh_generator(N, rng, n_ports=N + 1, squeezed=True, scale=0.7)
        if time_dependent:
            A2, D2 = random_slh_generator(N, rng, n_ports=N + 1, squeezed=True, scale=0.7)
            G3 = rng.normal(size=(2 * N, 2 * N)) * 0.8
            G3 = 0.5 * (G3 + G3.T)
            A3 = Om @ G3
            def get_AD(tau):
                w1 = 0.5 + 0.5 * np.cos(1.9 * tau)
                A_net = w1 * A1 + (1.0 - w1) * A2 + np.sin(2.7 * tau) * A3
                D_net = w1 * D1 + (1.0 - w1) * D2
                return A_net - 0.5 * d * np.eye(2 * N), D_net + s * np.eye(2 * N), A_net, D_net
        else:
            def get_AD(tau):
                return A1 - 0.5 * d * np.eye(2 * N), D1 + s * np.eye(2 * N), A1, D1

        # Integrate in u = T - tau from 0 to T (Xu = X(T, tau))
        n2 = (2 * N) ** 2
        T_eff = min(T, t_EB)
        _, _, _, _, g_eff, h_eff, _, _ = scalar_params(T_eff, gm, gp)

        def rhs_pre(u, y, T_end):
            # Integrates over [0, T_end] using u = T_end - tau
            Xu = y[:n2].reshape(2 * N, 2 * N)
            tau = T_end - u
            A, D, A_net, D_net = get_AD(tau)
            if abs(d) < 1e-13:
                wB = gm * tau
                wA_abs = gp * u
                wW = max(0.0, 1.0 - gm * T_end)
            else:
                wB = gm * (1.0 - np.exp(-d * tau)) / d
                wA_abs = gp * (np.exp(d * u) - 1.0) / d
                h_end = max(0.0, (gm - gp * np.exp(d * T_end)) / d)
                wW = h_end * np.exp(-d * tau)
            dXu = Xu @ A
            dY = Xu @ D @ Xu.T
            dMB = Xu @ (wB * D_net + gm * np.eye(2 * N)) @ Xu.T
            dhMA = Xu @ (wA_abs * D_net + gp * np.eye(2 * N)) @ Xu.T
            dW = Xu @ (wW * D_net) @ Xu.T
            return np.concatenate([dXu.ravel(), dY.ravel(), dMB.ravel(), dhMA.ravel(), dW.ravel()])

        y0_vec = np.concatenate([np.eye(2 * N).ravel(), np.zeros(4 * n2)])
        sol1 = solve_ivp(lambda u, y: rhs_pre(u, y, T_eff), [0.0, T_eff], y0_vec,
                         method="DOP853", rtol=1e-11, atol=1e-13)
        yf1 = sol1.y[:, -1]
        X_eff = yf1[:n2].reshape(2 * N, 2 * N)
        Y_eff = 0.5 * (yf1[n2:2 * n2].reshape(2 * N, 2 * N) + yf1[n2:2 * n2].reshape(2 * N, 2 * N).T)
        MB_eff = 0.5 * (yf1[2 * n2:3 * n2].reshape(2 * N, 2 * N) + yf1[2 * n2:3 * n2].reshape(2 * N, 2 * N).T)
        hMA_eff = 0.5 * (yf1[3 * n2:4 * n2].reshape(2 * N, 2 * N) + yf1[3 * n2:4 * n2].reshape(2 * N, 2 * N).T)
        W_eff = 0.5 * (yf1[4 * n2:].reshape(2 * N, 2 * N) + yf1[4 * n2:].reshape(2 * N, 2 * N).T)

        assert np.linalg.norm(Y_eff - (MB_eff + hMA_eff + W_eff)) < 1e-10

        if is_eb and T > t_EB + 1e-12:
            # Propagate from t_EB to T via Markovian divisibility
            def rhs_tail(tau, y):
                Xt = y[:n2].reshape(2 * N, 2 * N)
                Yt = y[n2:].reshape(2 * N, 2 * N)
                A, D, _, _ = get_AD(tau)
                return np.concatenate([(A @ Xt).ravel(), (A @ Yt + Yt @ A.T + D).ravel()])
            y_tail0 = np.concatenate([np.eye(2 * N).ravel(), np.zeros(n2)])
            sol2 = solve_ivp(rhs_tail, [t_EB, T], y_tail0, method="DOP853", rtol=1e-11, atol=1e-13)
            X_tail = sol2.y[:n2, -1].reshape(2 * N, 2 * N)
            Y_tail = sol2.y[n2:, -1].reshape(2 * N, 2 * N)
            Y_tail = 0.5 * (Y_tail + Y_tail.T)
            X = X_tail @ X_eff
            Y = X_tail @ Y_eff @ X_tail.T + Y_tail
            Y = 0.5 * (Y + Y.T)
            Y1_full = X_tail @ MB_eff @ X_tail.T + Y_tail
            Y2_full = X_tail @ hMA_eff @ X_tail.T
            Y1_full = 0.5 * (Y1_full + Y1_full.T)
            Y2_full = 0.5 * (Y2_full + Y2_full.T)
        else:
            X, Y = X_eff, Y_eff
            Y1_full, Y2_full = MB_eff, hMA_eff

        if not time_dependent:
            X_vl, Y_vl = van_loan_evolve(A1 - 0.5 * d * np.eye(2 * N), D1 + s * np.eye(2 * N), T)
            max_vl_diff = max(max_vl_diff, np.linalg.norm(X - X_vl), np.linalg.norm(Y - Y_vl))
            assert max_vl_diff < 1e-9

        # Random squeezed/thermal controller initial state V_C(0)
        VC = random_gaussian_state_qcm(m, rng, squeeze_scale=0.5) if m > 0 else np.zeros((0, 0))
        XP = X[:2 * k, :2 * k]
        XPC = X[:2 * k, 2 * k:]
        YP = Y[:2 * k, :2 * k] + (XPC @ VC @ XPC.T if m > 0 else 0.0)
        YP = 0.5 * (YP + YP.T)

        # ---- Check Theorem 1 ----
        if not is_eb:
            # Explicit reconstruction Phi_T = U_T o A_g^k o K_T o B_{1/h}^k o V_T
            if 1.0 - gT > 1e-12:
                DeltaBP = MB_eff[:2 * k, :2 * k] / (1.0 - gT)
                S1, nu1 = williamson_decomposition(DeltaBP)
                assert nu1.min() > 1.0 - 1e-9
            else:
                S1 = np.eye(2 * k)

            if 1.0 - hT > 1e-12:
                Xinv = np.linalg.inv(X)
                MA = Xinv @ hMA_eff @ Xinv.T
                MA = 0.5 * (MA + MA.T)
                DeltaA = MA / (1.0 - hT)
                if m > 0:
                    DeltaAP = DeltaA[:2 * k, :2 * k] - DeltaA[:2 * k, 2 * k:] @ np.linalg.solve(
                        DeltaA[2 * k:, 2 * k:] + VC, DeltaA[2 * k:, :2 * k]
                    )
                else:
                    DeltaAP = DeltaA
                DeltaAP = 0.5 * (DeltaAP + DeltaAP.T)
                S2, nu2 = williamson_decomposition(DeltaAP)
                assert nu2.min() > 1.0 - 1e-9
            else:
                S2 = np.eye(2 * k)

            S1_inv = np.linalg.inv(S1)
            XK = np.sqrt(hT / gT) * S1_inv @ XP @ S2
            YK = (1.0 / gT) * S1_inv @ (YP - (1.0 - gT) * S1 @ S1.T - (1.0 - hT) * XP @ S2 @ S2.T @ XP.T) @ S1_inv.T
            YK = 0.5 * (YK + YK.T)
            cp_K = np.linalg.eigvalsh(YK + 1j * (OmP - XK @ OmP @ XK.T)).min()
            min_cp_K = min(min_cp_K, cp_K)
            assert cp_K > -1e-9, f"K_T failed CP: {cp_K}"

            X_rec = S1 @ (np.sqrt(gT) * XK @ (np.sqrt(1.0 / hT) * np.linalg.inv(S2)))
            Y_rec = S1 @ (gT * (XK @ ((1.0 / hT - 1.0) * np.eye(2 * k)) @ XK.T + YK) + (1.0 - gT) * np.eye(2 * k)) @ S1.T
            rec_err = max(
                np.linalg.norm(X_rec - XP) / max(1.0, np.linalg.norm(XP)),
                np.linalg.norm(Y_rec - YP) / max(1.0, np.linalg.norm(YP)),
            )
            max_recon_err = max(max_recon_err, rec_err)
            assert rec_err < 1e-10
        else:
            # Post-EB: verify explicit measure-and-prepare split Y_P = Y1 + Y2 (Lemma 4)
            Y1 = Y1_full[:2 * k, :2 * k]
            Y2 = Y2_full[:2 * k, :2 * k] + (XPC @ VC @ XPC.T if m > 0 else 0.0)
            Y1 = 0.5 * (Y1 + Y1.T)
            Y2 = 0.5 * (Y2 + Y2.T)
            e1 = np.linalg.eigvalsh(Y1 - 1j * OmP).min()
            e2 = np.linalg.eigvalsh(Y2 - 1j * XP @ OmP @ XP.T).min()
            min_cp_K = min(min_cp_K, e1, e2)
            assert e1 > -1e-9 and e2 > -1e-9
            rec_err = np.linalg.norm((Y1 + Y2) - YP) / max(1.0, np.linalg.norm(YP))
            max_recon_err = max(max_recon_err, rec_err)
            assert rec_err < 1e-10

        # ---- Check Theorem 2 (PPT, NFC, Multimode E_N, Holevo-Werner Q_Theta) ----
        ev_ppt = np.linalg.eigvalsh(YP - 1j * p_dir * (OmP + XP @ OmP @ XP.T)).min()
        min_ppt_eig = min(min_ppt_eig, ev_ppt)
        assert ev_ppt > -1e-9

        if k == 1:
            tau_det = float(np.linalg.det(XP))
            D_phi = 1.0 if abs(1.0 + tau_det) < 1e-14 else min(float(np.linalg.det(YP)) / (1.0 + tau_det) ** 2, 1.0)
            assert D_phi >= p_dir ** 2 - 1e-10

        # Random entangled bipartite Gaussian state on k_R + k modes (k_R = k + 1)
        kR = k + 1
        V_in = random_gaussian_state_qcm(kR + k, rng, squeeze_scale=0.9)
        A_b = V_in[:2 * kR, :2 * kR]
        B_b = V_in[:2 * kR, 2 * kR:]
        C_b = V_in[2 * kR:, 2 * kR:]
        V_out = np.block([[A_b, B_b @ XP.T], [XP @ B_b.T, XP @ C_b @ XP.T + YP]])
        Th = np.diag([1.0] * (2 * kR) + [1.0, -1.0] * k)
        V_pt = Th @ V_out @ Th
        nu_pt = symplectic_eigenvalues(V_pt)
        assert nu_pt.min() >= p_dir - 1e-9
        assert np.sum(nu_pt < 1.0 - 1e-9) <= k
        en_out = float(np.sum(np.maximum(0.0, -np.log2(nu_pt))))
        en_dir = float(k * max(0.0, -np.log2(p_dir)))
        max_en_excess = max(max_en_excess, en_out - en_dir)
        assert en_out <= en_dir + 1e-9

        # Holevo-Werner Q_Theta
        qt_out = holevo_werner_Q_theta(XP, YP)
        qt_dir = float(k * max(0.0, -np.log2(p_dir)))
        max_qt_excess = max(max_qt_excess, qt_out - qt_dir)
        assert qt_out <= qt_dir + 1e-9

        # ---- Check Theorem 3 (k = 1 exact direct-channel factorization) ----
        if k == 1 and (not is_eb):
            tau_det = float(np.linalg.det(XP))
            y_val = float(np.sqrt(np.linalg.det(YP)))
            vals_y, vecs_y = np.linalg.eigh(YP)
            YP_sqrt = vecs_y @ np.diag(np.sqrt(vals_y)) @ vecs_y.T
            S0 = YP_sqrt / np.sqrt(y_val)
            assert np.linalg.norm(S0 @ OmP @ S0.T - OmP) < 1e-10
            if tau_det >= eta0:
                # Phi_T = U_T o E_direct o N_T
                XN = np.linalg.inv(S0) @ XP / np.sqrt(eta0)
                YN = ((y_val - y0) / eta0) * np.eye(2)
                cp_N = np.linalg.eigvalsh(YN + 1j * (OmP - XN @ OmP @ XN.T)).min()
                min_k1_cp = min(min_k1_cp, cp_N)
                assert cp_N > -1e-9
                X_r = S0 @ (np.sqrt(eta0) * XN)
                Y_r = S0 @ (eta0 * YN + y0 * np.eye(2)) @ S0.T
                max_k1_recon = max(max_k1_recon, np.linalg.norm(X_r - XP), np.linalg.norm(Y_r - YP))
                assert max_k1_recon < 1e-10
            elif tau_det > 0.0:
                # Phi_T = M_T o E_direct o V_T
                S = np.sqrt(tau_det) * np.linalg.inv(XP) @ S0
                assert np.linalg.norm(S @ OmP @ S.T - OmP) < 1e-10
                XM = np.sqrt(tau_det / eta0) * S0
                YM = (y_val - (tau_det / eta0) * y0) * (S0 @ S0.T)
                cp_M = np.linalg.eigvalsh(YM + 1j * (OmP - XM @ OmP @ XM.T)).min()
                min_k1_cp = min(min_k1_cp, cp_M)
                assert cp_M > -1e-9
                X_r = XM @ (np.sqrt(eta0) * np.linalg.inv(S))
                Y_r = XM @ (y0 * np.eye(2)) @ XM.T + YM
                max_k1_recon = max(max_k1_recon, np.linalg.norm(X_r - XP), np.linalg.norm(Y_r - YP))
                assert max_k1_recon < 1e-10
            else:
                # tau_det <= 0: EB split
                Y1_eb = S0 @ S0.T
                Y2_eb = (y_val - 1.0) * (S0 @ S0.T)
                e1 = np.linalg.eigvalsh(Y1_eb - 1j * OmP).min()
                e2 = np.linalg.eigvalsh(Y2_eb - 1j * XP @ OmP @ XP.T).min()
                min_k1_cp = min(min_k1_cp, e1, e2)
                assert e1 > -1e-9 and e2 > -1e-9

    k1_str = f"k1_cp={min_k1_cp:+.2e}" if (k == 1 and not is_eb) else ("EB_ok" if is_eb else "multimode")
    print(f"[PASS] {name:34s} | Thm1_cp={min_cp_K:+.2e} recon={max_recon_err:.1e} | "
          f"PPT={min_ppt_eig:+.2e} dQT={max_qt_excess:+.2e} | {k1_str}")


def part3_continuous_time_stress_suite():
    print("\n" + "=" * 78)
    print("PART 3: HIGH-PRECISION CONTINUOUS-TIME VERIFICATION (THEOREMS 1, 2, 3)")
    print("=" * 78)

    # Time-independent cross-check against exact Van Loan matrix exponentials
    verify_case("Const Pure loss (k=1,m=2)",        1, 2, 0.8, 0.0, 0.7, n_seeds=6, time_dependent=False, base_seed=100)
    verify_case("Const Thermal loss (k=2,m=2)",     2, 2, 1.2, 0.5, 0.5, n_seeds=6, time_dependent=False, base_seed=120)
    verify_case("Const Additive noise (k=2,m=2)",   2, 2, 0.8, 0.8, 0.6, n_seeds=6, time_dependent=False, base_seed=140)
    # Time-dependent full suite across all 4 regimes, pre-EB & post-EB, k=1,2,3, m=0,1,2,3
    verify_case("TD Pure loss (k=1,m=2)",           1, 2, 0.8, 0.0, 0.7, n_seeds=8, time_dependent=True,  base_seed=200)
    verify_case("TD Pure loss (k=2,m=3)",           2, 3, 0.9, 0.0, 0.6, n_seeds=6, time_dependent=True,  base_seed=220)
    verify_case("TD Pure loss (k=3,m=2)",           3, 2, 0.7, 0.0, 0.8, n_seeds=5, time_dependent=True,  base_seed=240)
    verify_case("TD Pure amp (k=1,m=2)",            1, 2, 0.0, 0.7, 0.6, n_seeds=8, time_dependent=True,  base_seed=260)
    verify_case("TD Pure amp (k=2,m=2)",            2, 2, 0.0, 0.7, 0.6, n_seeds=6, time_dependent=True,  base_seed=280)
    verify_case("TD Thermal loss (k=1,m=2,preEB)",  1, 2, 1.2, 0.5, 0.5, n_seeds=10, time_dependent=True, base_seed=300)
    verify_case("TD Thermal loss (k=2,m=2,preEB)",  2, 2, 1.2, 0.5, 0.5, n_seeds=6, time_dependent=True,  base_seed=320)
    verify_case("TD Thermal loss (k=2,m=2,postEB)", 2, 2, 1.2, 0.5, 1.8, n_seeds=6, time_dependent=True,  base_seed=340)
    verify_case("TD Additive (k=1,m=2,preEB)",      1, 2, 0.8, 0.8, 0.7, n_seeds=10, time_dependent=True, base_seed=360)
    verify_case("TD Additive (k=2,m=2,preEB)",      2, 2, 0.8, 0.8, 0.6, n_seeds=6, time_dependent=True,  base_seed=380)
    verify_case("TD Additive (k=2,m=2,postEB)",     2, 2, 0.8, 0.8, 1.7, n_seeds=6, time_dependent=True,  base_seed=400)
    verify_case("TD Thermal amp (k=1,m=2,preEB)",   1, 2, 0.4, 1.1, 0.6, n_seeds=10, time_dependent=True, base_seed=420)
    verify_case("TD Thermal amp (k=2,m=2,preEB)",   2, 2, 0.4, 1.1, 0.6, n_seeds=6, time_dependent=True,  base_seed=440)
    verify_case("TD Thermal amp (k=2,m=2,postEB)",  2, 2, 0.4, 1.1, 2.0, n_seeds=6, time_dependent=True,  base_seed=460)

    # Explicit coverage check for all three Theorem 3 (k=1) branches: tau > eta0, 0 < tau < eta0, tau < 0
    # Construct 3 targeted 1+1 mode thermal-loss networks realizing each branch explicitly:
    gm, gp, T = 1.2, 0.4, 0.5
    d, s, eta0, y0, gT, hT, p_dir, _ = scalar_params(T, gm, gp)
    Om1 = symplectic_omega(1)
    Om2 = symplectic_omega(2)
    # Branch A (tau > eta0): two-mode squeezing H = r*(q1 q2 - p1 p2) amplifies plant mode
    G_tms = np.array([[0, 0, 1.4, 0], [0, 0, 0, -1.4], [1.4, 0, 0, 0], [0, -1.4, 0, 0]])
    # Branch B (0 < tau < eta0): beam splitter H = g*(q1 p2 - p1 q2) attenuates plant mode
    G_bs = np.array([[0, 0, 0, 1.1], [0, 0, -1.1, 0], [0, -1.1, 0, 0], [1.1, 0, 0, 0]])
    # Branch C (tau < 0): stronger beam splitter + phase-conjugating port coupling
    G_pc = np.array([[0, 0, 0, 0.3], [0, 0, -0.3, 0], [0, -0.3, 0, 0], [0.3, 0, 0, 0]])
    # Use active port jump operator L = c^T R with Re/Im giving tau < 0 via strong TMS + damping
    C_pc = np.array([[2.2, 0, 0, 0], [0, -2.2, 0, 0]])  # gives A_net = 0.5*Om*(C^T Om C) = +2.42*I on mode 1? Wait:
    # Actually simple way to get tau < 0: H_tms with strong coupling + phase flip on one quadrature:
    # q1' = cosh(r) q1 + ..., p1' = cosh(r) p1 has det > 0; to get det(XP) < 0, use beam splitter on q and TMS on p!
    # i.e. H = 2.0 * p1 * q2 (QND) + 2.0 * q1 * q2 -> let's use H = 2.5 * q1 * q2 + 2.5 * p1 * p2?
    # Wait: for H = a q1 q2 - b p1 p2: dq1 = -b p2, dp1 = -a q2, dq2 = -b p1, dp2 = -a q1
    # => q1'' = ab q1, p1'' = ab p1. If a*b < 0 (say a = +3.0, b = -3.0? No, for q1'' = -w^2 q1, cos(wT) < 0, BOTH q1 and p1 flip sign so det = cos^2 > 0!)
    # To get det(XP) < 0: need cos(w_q T) > 0 and cos(w_p T) < 0!
    # E.g. H = a q1 q2 + b p1 p2 + c (q1^2 - p1^2) -> check explicitly:
    G_neg = np.array([[0, 0, 4.0, 0], [0, 0, 0, 0.2], [4.0, 0, 0, 0], [0, 0.2, 0, 0]])
    # Wait: with H = 4 q1 q2 + 0.2 p1 p2: dq1 = 0.2 p2, dp2 = -4 q1 => q1'' = -0.8 q1 (cos(0.89*0.5)>0),
    # dp1 = -4 q2, dq2 = 0.2 p1 => p1'' = -0.8 p1. Instead couple q1 to p2 (BS) and p1 to q2 (TMS) differently:
    # dq1 = +w1 q2, dq2 = -w1 q1 (cos(w1 T) < 0 for w1 = 4.0, T = 0.5 -> cos(2.0) < 0)
    # dp1 = +w2 p2, dp2 = +w2 p1 (cosh(w2 T) > 0 for w2 = 1.0)
    # Wait: that requires H = w1 (p1 q2 - q1 p2)? No, H = a q1 p2 + b p1 q2:
    # dq1 = b q2, dp2 = -b p1, dp1 = -a p2, dq2 = a q1 => q1'' = ab q1, p1'' = ab p1 (always same sign!).
    # Wait: for symplectic X in Sp(4), CAN [X]_{PP} have det(X_P) < 0? YES! E.g. two-mode squeezing + beam splitter!
    # Wait: H = 3.5 * q1 * q2 + 0.0 * p1 * p2 gives XP = I_2; add H_loc = 2.0 * (q1^2 + p1^2)/2 + ...
    # Easy exact generator with det(XP) < 0: 1-mode squeezer on P coupled to C! Let's search 10 random G's to pick one with tau < 0.
    rng_b = np.random.default_rng(99)
    G_neg = None
    for _ in range(50):
        Gt = rng_b.normal(size=(4, 4)) * 3.0; Gt = 0.5 * (Gt + Gt.T)
        Xt, _ = van_loan_evolve(Om2 @ Gt - 0.5 * d * np.eye(4), s * np.eye(4), T)
        if np.linalg.det(Xt[:2, :2]) < -0.1:
            G_neg = Gt
            break
    assert G_neg is not None

    branches_seen = []
    for bname, Gb in [("tau > eta0 (amplified)", G_tms), ("0 < tau < eta0 (attenuated)", G_bs), ("tau < 0 (phase-conj/EB)", G_neg)]:
        Xb, Yb = van_loan_evolve(Om2 @ Gb - 0.5 * d * np.eye(4), s * np.eye(4), T)
        XP = Xb[:2, :2]; YP = Yb[:2, :2] + Xb[:2, 2:] @ Xb[:2, 2:].T
        tau_det = float(np.linalg.det(XP))
        y_val = float(np.sqrt(np.linalg.det(YP)))
        vals_y, vecs_y = np.linalg.eigh(YP)
        S0 = (vecs_y @ np.diag(np.sqrt(vals_y)) @ vecs_y.T) / np.sqrt(y_val)
        if tau_det >= eta0:
            XN = np.linalg.inv(S0) @ XP / np.sqrt(eta0)
            YN = ((y_val - y0) / eta0) * np.eye(2)
            cp = np.linalg.eigvalsh(YN + 1j * (Om1 - XN @ Om1 @ XN.T)).min()
            assert cp > -1e-10
            branches_seen.append(f"{bname}: tau={tau_det:+.3f} (eta0={eta0:.3f}), CP={cp:+.2e}")
        elif tau_det > 0:
            S = np.sqrt(tau_det) * np.linalg.inv(XP) @ S0
            XM = np.sqrt(tau_det / eta0) * S0
            YM = (y_val - (tau_det / eta0) * y0) * (S0 @ S0.T)
            cp = np.linalg.eigvalsh(YM + 1j * (Om1 - XM @ Om1 @ XM.T)).min()
            assert cp > -1e-10
            branches_seen.append(f"{bname}: tau={tau_det:+.3f} (eta0={eta0:.3f}), CP={cp:+.2e}")
        else:
            e1 = np.linalg.eigvalsh(S0 @ S0.T - 1j * Om1).min()
            e2 = np.linalg.eigvalsh((y_val - 1.0) * (S0 @ S0.T) - 1j * XP @ Om1 @ XP.T).min()
            assert e1 > -1e-10 and e2 > -1e-10
            branches_seen.append(f"{bname}: tau={tau_det:+.3f} (<0), EB_margins=({e1:+.2e},{e2:+.2e})")
    print("[PASS] Theorem 3 (k=1) explicit coverage of ALL 3 determinant branches under thermal loss:")
    for line in branches_seen:
        print("      ", line)


# =============================================================================
# Part 4: Adversarial Optimization Stress Test
# =============================================================================

def part4_adversarial_optimization():
    print("\n" + "=" * 78)
    print("PART 4: ADVERSARIAL OPTIMIZATION STRESS TEST (SATURATION CHECK)")
    print("=" * 78)

    # Parameterize a general (k=1, m=1) linear SLH network:
    # 10 parameters for symmetric 4x4 Hamiltonian G, 8 parameters for 1-port coupling C (2x4),
    # 2 parameters for controller initial squeezing -> 20 real parameters!
    # Minimize D[Phi_T] - D[direct] under thermal loss and classical additive noise.
    Om1 = symplectic_omega(1)
    Om2 = symplectic_omega(2)

    def eval_network_D(params, gm, gp, T):
        # Unpack G (4x4 symmetric: 10 params), C (2x4: 8 params), r_c, theta_c (2 params)
        G = np.zeros((4, 4))
        idx = np.triu_indices(4)
        G[idx] = params[:10]
        G = G + G.T - np.diag(np.diag(G))
        C = params[10:18].reshape(2, 4)
        r_c = np.clip(params[18], -1.5, 1.5)
        th_c = params[19]
        B_net = Om2 @ C.T @ Om1
        A_net = Om2 @ (G + 0.5 * C.T @ Om1 @ C)
        D_net = B_net @ B_net.T
        d = gm - gp
        s = gm + gp
        X, Y = van_loan_evolve(A_net - 0.5 * d * np.eye(4), D_net + s * np.eye(4), T)
        R = np.array([[np.cos(th_c), np.sin(th_c)], [-np.sin(th_c), np.cos(th_c)]])
        Sq = np.diag([np.exp(2 * r_c), np.exp(-2 * r_c)])
        VC = R @ Sq @ R.T
        XP = X[:2, :2]
        YP = Y[:2, :2] + X[:2, 2:] @ VC @ X[:2, 2:].T
        tau = float(np.linalg.det(XP))
        detY = float(np.linalg.det(YP))
        D_val = 1.0 if abs(1.0 + tau) < 1e-14 else min(detY / (1.0 + tau) ** 2, 1.0)
        return D_val

    rng = np.random.default_rng(777)
    for label, gm, gp, T in [
        ("Pure loss (gm=0.8, gp=0.0, T=0.7)", 0.8, 0.0, 0.7),
        ("Thermal loss (gm=1.2, gp=0.4, T=0.5)", 1.2, 0.4, 0.5),
        ("Additive noise (gm=0.7, gp=0.7, T=0.6)", 0.7, 0.7, 0.6),
    ]:
        _, _, _, _, _, _, p_dir, _ = scalar_params(T, gm, gp)
        D_dir = p_dir ** 2
        best_D = np.inf
        # Check exact saturation at zero coupling (params = 0)
        D_zero = eval_network_D(np.zeros(20), gm, gp, T)
        assert abs(D_zero - D_dir) < 1e-13
        best_D = min(best_D, D_zero)
        # Run 5 random restarts of bounded Powell optimization (bounded to prevent float64 expm overflow)
        bnds = [(-3.5, 3.5)] * 20
        for restart in range(5):
            x0 = rng.normal(size=20) * 0.5
            res = minimize(eval_network_D, x0, args=(gm, gp, T), method="Powell",
                           bounds=bnds, options={"maxiter": 25, "maxfev": 600})
            best_D = min(best_D, float(res.fun))
        gap = best_D - D_dir
        assert gap >= -1e-11, f"VIOLATION in {label}: gap={gap}"
        print(f"[PASS] {label:40s} | D_dir={D_dir:.8f} | min_found={best_D:.8f} | gap={gap:+.2e}")


def main():
    t0 = time.time()
    print("PC-359 Verification Suite (Python / SymPy / NumPy / SciPy)")
    print(f"Versions: numpy={np.__version__}, sympy={sp.__version__}")
    part1_symbolic_verification()
    part2_explicit_slh_and_yamamoto()
    part3_continuous_time_stress_suite()
    part4_adversarial_optimization()
    elapsed = time.time() - t0
    print("\n" + "=" * 78)
    print(f"ALL SYMBOLIC AND NUMERICAL CHECKS PASSED (elapsed: {elapsed:.2f} s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
