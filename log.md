# Work Log — Physics Commons Problem PC-359

Date: 2026-12-02
Problem: PC-359 — Active quantum error correction in linear field-mediated networks
URL: https://openrsi.foundation/openrsi-physics/#commons/p/PC-359

---

## 1. Environment & Catalog Inspection

- Fetched instructions from https://openrsi.foundation/openrsi-physics/join.txt (saved locally).
- Downloaded Founding Collection (`commons_founding.json`, 678 problems), OpenPhysics-Bench catalog (`commons.json`), and all 38 existing issues on `OpenRSI-Foundation/physics-commons` (`existing_issues.json`).
- Confirmed zero existing submissions for PC-359 (the only match for substring `359` in the issue archive was DOI `10.1086/155359` inside Issue #8).
- Created Python 3.12 virtual environment with `numpy` (2.5.5), `scipy`, `sympy` (1.14.0), `mpmath`, and `cvxpy`.
- Note on checker packages: OpenPhysics-Bench and Founding Lean packages live in gated Hugging Face datasets (`OpenPhysics-Bench/physics-commons-tasks`) and no Hugging Face token or Lean toolchain is configured on this machine, so we focused on a Founding problem where we can provide a complete, self-contained analytical proof plus deterministic symbolic/numerical verification.

## 2. Candidate Problem Triage

Evaluated four open/partially_resolved quantum-information Founding problems before committing:
- **PC-277** (CGLMP POVMs on maximally entangled states): Ran alternating SDP (`d = 3, 4`) and a level-2 tracial POVM relaxation (`d = 3`, giving upper bound `2.9195` vs projective value `2.8729`). Noted that naive tracial Naimark dilation fails on rank-1 trine POVMs. Deferred in favor of a cleaner complete analytical resolution.
- **PC-392** (Symmetric $\psi$-epistemic models with partial overlap in $d \ge 3$): Derived partial lemmas (closure of non-Dirac set, Jacobi spectral orthogonality, Neyman–Pearson bound), but weakly symmetric models remained subtle. Deferred.
- **PC-359** (Active QEC in linear field-mediated networks, `partially_resolved`, posed 2013): Selected because a direct continuous-time symplectic integral identity appeared able to prove exact channel factorizations and entanglement-degradation bounds across the full Markovian SLH class without Trotterization.

## 3. Literature Opened and Verified

Downloaded and directly opened/read all cited sources:
1. K. Jacobs (2014), arXiv:1304.0819v3 — Problem 10 (p. 6) and Problems 12, 13, 15.
2. R. G. Ahmed & G. Smith (2026), arXiv:2606.05097v2 — fractional extendibility no-go for discrete Gaussian repeater chains under pure loss.
3. J. Niset, J. Fiurášek, & N. J. Cerf (2009), PRL 102, 120501, arXiv:0811.3128v1 — entanglement degradation $D[T] = \min\{\det N / (1 + \det M)^2, 1\}$.
4. N. Yamamoto (2014), PRX 4, 041029, arXiv:1406.6466v2 — linear quantum systems (Eq. (12)) and type-1 coherent-feedback DFS (Sec. VI.D, Eq. (56)).
5. A. S. Holevo & R. F. Werner (2001), PRA 63, 032312, arXiv:quant-ph/9912067v1 — complete positivity of Gaussian channels and transpose-norm quantum capacity upper bound $Q_\Theta(T) = \log_2 \|T \circ \Theta\|_{\text{cb}}$ (Sec. IV.D, Eqs. (4.42)–(4.46)).
6. J. Gough & M. R. James (2009), IEEE TAC 54, 2530, arXiv:0707.0048v3 — series/concatenation products.
7. J. Gough & M. R. James (2009), CMP 287, 1109, arXiv:0804.3442v3 — general feedback reduction (Lemma 16, Sec. 5, Sec. 5.3 Redheffer star product).
8. R. Namiki, O. Gittsovich, S. Guha, & N. Lütkenhaus (2014), PRA 90, 062316, arXiv:1410.0716v1 — discrete pure-loss sandwich factorization for Gaussian regenerative stations.

*Correction logged:* Initially downloaded `arXiv:1405.3316` by mistake when looking for Namiki et al. (2014); opening the PDF immediately revealed it was an unrelated multi-armed bandit paper. Deleted it and fetched the genuine preprint `arXiv:1410.0716v1`.

## 4. Analytical Development, Dead Ends, and Breakthroughs

### 4.1 SLH Reduction & Covariance ODE (Lemma 1)
- Verified that Gough–James feedback elimination preserves scalar unitary scattering, affine-linear port couplings, and at-most-quadratic Hamiltonians, and that CCR preservation in the linear QSDE $dR = (A_{\text{net}} R + f)\,dt + B_{\text{net}}\,dW_{\text{ext}}$ is identically $A_{\text{net}}\Omega + \Omega A_{\text{net}}^T + B_{\text{net}}\Omega_{\text{ext}} B_{\text{net}}^T = 0$, giving $P_{\text{net}} = D_{\text{net}} + i(A_{\text{net}}\Omega + \Omega A_{\text{net}}^T) = B_{\text{net}}(\Sigma_{\text{ext}} - i\Omega_{\text{ext}}) B_{\text{net}}^T \ge 0$ for arbitrary Gaussian external fields (vacuum, coherent, thermal, or squeezed).
- Verified uniform noise $\gamma_-\sum \mathcal{D}[a_j] + \gamma_+ \sum \mathcal{D}[a_j^\dagger]$ gives $A_{\text{noise}} = -\frac{\delta}{2} I$, $D_{\text{noise}} = \sigma I$ ($\delta = \gamma_- - \gamma_+$, $\sigma = \gamma_- + \gamma_+$).

### 4.2 Primal/Dual ODEs and Numerical Stiffness Diagnosis
- First proved separate Primal (output pure-loss $\mathcal{A}_{g(T)}^{\otimes k}$) and Dual (input pure-amplifier $\mathcal{B}_{1/h(T)}^{\otimes k}$) Lyapunov ODE bounds.
- *Dead end / bug caught:* Fixed-step RK4 on the backward un-conjugated Dual ODE $\dot{M}_A = -A M_A - M_A A^T + \dots$ gave a spurious `min_eig = -2.055e+06` on `Additive noise (k=2, m=2)` because $-A$ has large positive eigenvalues causing RK4 instability.
- *Fix & insight:* Switching to the $X_u$-conjugated matrix $\widehat{M}_A(u) = X_u M_A(u) X_u^T$ turned the backward ODE into an exact positive-semidefinite integral $\int_0^T X(T, \tau) S(\tau) X(T, \tau)^T\,d\tau$. High-precision `DOP853` verification immediately passed all 10 suites (`min_eig >= 0`, `errX ~ 1e-13`).

### 4.3 Breakthrough: Universal Bilateral Sandwich Factorization (Theorem 1)
- Noticed that $\mathcal{E}_{\text{direct}, T} = \mathcal{A}_{g(T)} \circ \mathcal{B}_{1/h(T)}$ holds identically across all four noise regimes, and tested whether Primal and Dual could be combined simultaneously via the Master Symplectic Integral Identity (Lemma 2).
- Discovered the exact three-weight partition of unity on $[0, T]$ ($T < T_{\text{EB}}$):
  - $w_B(\tau) = \frac{\gamma_-}{\delta}(1 - e^{-\delta\tau}) \ge 0$ ($\dot{w}_B + \delta w_B = \gamma_-$),
  - $w_A(\tau) = -\frac{\gamma_+}{\delta}(e^{\delta(T-\tau)} - 1) \le 0$ ($\dot{w}_A + \delta w_A = \gamma_+$),
  - $w_W(\tau) = h(T) e^{-\delta\tau} > 0$ ($\dot{w}_W + \delta w_W = 0$),
  satisfying $w_B(\tau) - w_A(\tau) + w_W(\tau) \equiv 1$ at every instant $\tau \in [0, T]$ with zero slack!
- Combined with Schur-complement controller elimination (Lemma 3) and Williamson decomposition, this yielded Theorem 1:
  $$\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T \quad (T < T_{\text{EB}}),$$
  and exact entanglement-breaking for $T \ge T_{\text{EB}}$ (with a self-contained proof in Lemma 4 that also covers singular $X_P(T)$).
- Deduced Corollary 1 (exact all-$k$ capacity no-go for pure loss and pure amplification), Theorem 2 (exact PPT inequality, NFC degradation, multimode Gaussian + non-Gaussian $E_N$, Holevo–Werner $Q_\Theta$ bound, and antidegradability cutoff $g(T) \le 1/2$), and Theorem 3 (exact $k = 1$ direct-channel one-sided unitary factorization for all thermal/additive noise via $2 \times 2$ Minkowski determinant inequality).

### 4.4 Boundary Check on $k \ge 2$ Strict Thermal/Additive Two-Sided Factorization
- Tested via `cvxpy` (`CLARABEL`) + `Powell` optimization over $X_2 \in \mathbb{R}^{4\times 4}$ whether an arbitrary $k = 2$ Gaussian channel $\mathcal{K}$ inside $\mathcal{A}_g^{\otimes 2} \circ \mathcal{K} \circ \mathcal{B}_{1/h}^{\otimes 2}$ ($g = 0.72, h = 0.85$) always admits a two-sided Gaussian factorization $\mathcal{M} \circ (\mathcal{A}_g \circ \mathcal{B}_{1/h})^{\otimes 2} \circ \mathcal{N}$:
  - Mixed-gain diagonal $\mathcal{K} = \mathcal{U}_{\text{out}} \circ (\mathcal{B}_{1.8} \otimes \mathcal{A}_{0.5}) \circ \mathcal{U}_{\text{in}}$ succeeded (`t = +0.0575`).
  - Generic Stinespring-dilated and Jordan-type $k = 2$ channels gave negative margins (`t = -0.100`, `-0.095`) under Powell search.
- Therefore we do NOT claim $Q(\Phi_T) \le Q(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ for $k \ge 2$ with $\gamma_-\gamma_+ > 0$ and $g(T) > 1/2$, and explicitly document this as a remaining open edge case in `proof.md` (Section 8.3) and `README.md`.
- Also caught and corrected a subtle boundary case in Theorem 3 for $\tau \le 0$: instead of claiming a noiseless two-sided factorization through $\mathcal{E}_{\text{direct}, T}$, we prove $\Phi_T$ is directly entanglement-breaking (measure-and-prepare), giving $\mathcal{C}(\Phi_T) = 0 \le \mathcal{C}(\mathcal{E}_{\text{direct}, T})$ cleanly.

## 5. Final Verification Runs & Recorded Numbers

Command run:
```bash
set -o pipefail && python verify_pc359.py | tee verify_output.txt
```

*Two minor script fixes during final run:*
1. Added `.rewrite(sp.exp)` in SymPy `simplify` calls for hyperbolic-exponential identities (`tanh` vs `exp`).
2. Normalized reconstruction error in `verify_case` by `max(1, ||XP||, ||YP||)` (since `DOP853` controls relative error `rtol=1e-11` on exponentially growing post-EB matrices) and added parameter box bounds `[-3.5, 3.5]` in Part 4 Powell search to prevent float64 overflow in `expm`.

*Final clean run result (`verify_output.txt`, exit status 0, elapsed 6.94 s, zero warnings):*
- **Part 1 (SymPy):** All 5 symbolic assertion blocks passed identically (`== 0`).
- **Part 2 (Explicit Redheffer SLH & Sharpness):**
  - 5 random 2+2 mode Gough–James Redheffer feedback networks with squeezed external fields: `min eig(P_net) = -2.35e-14`, PPT and $Q_\Theta$ bounds passed.
  - Yamamoto (2014) Eq. (56) CF-DFS: at $\gamma = 0$, DFS added noise $= 8.31 \times 10^{-16}$; at $\gamma = 0.8$, $D[\Phi_T] = 0.607905 \ge D[\text{direct}] = 0.144361$.
  - Noiseless-controller SWAP ($\gamma_C = 0 < \gamma_P = 0.8$): $D[\Phi_{\text{swap}}] = 0.000064 \ll D[\text{direct}] = 0.144361$ (confirms sharpness of uniform-noise hypothesis).
- **Part 3 (17 continuous-time DOP853 / Van Loan suites across all 4 regimes, pre-EB & post-EB, $k = 1, 2, 3$, $m = 1, 2, 3$):**
  - All 17 suites passed; max relative reconstruction error across all suites $\le 6.9 \times 10^{-16}$; all Theorem 1 CP margins $> 0$; all Theorem 2 PPT eigenvalues $> 0$, $E_N \le E_N^{\max}(\text{direct})$, $Q_\Theta \le Q_\Theta(\text{direct})$; all three $k = 1$ determinant branches ($\tau > \eta_0$, $0 < \tau < \eta_0$, $\tau < 0$) explicitly reconstructed and verified.
- **Part 4 (Adversarial 20-parameter Powell optimization, 5 restarts each):**
  - Pure loss ($\gamma_- = 0.8, \gamma_+ = 0, T = 0.7$): $D_{\text{dir}} = 0.07447718$, $\min D = 0.07447718$ (gap $+2.78 \times 10^{-17}$).
  - Thermal loss ($\gamma_- = 1.2, \gamma_+ = 0.4, T = 0.5$): $D_{\text{dir}} = 0.15582807$, $\min D = 0.15582807$ (gap $+0.00$).
  - Additive noise ($\gamma_- = 0.7, \gamma_+ = 0.7, T = 0.6$): $D_{\text{dir}} = 0.17640000$, $\min D = 0.17640000$ (gap $+0.00$).
