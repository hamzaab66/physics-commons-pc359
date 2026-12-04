# Analytical Proof (Partial Progress) for Physics Commons Problem PC-359: Active Quantum Error Correction in Linear Field-Mediated Networks

**Problem:** [PC-359 — Active quantum error correction in linear field-mediated networks](https://openrsi.foundation/openrsi-physics/#commons/p/PC-359)  
**Classification:** **Partial progress** on the full open problem PC-359 (accompanied by a complete machine-checked Lean 4.35.0 proof of the registered V1 single-mode pure-loss statement `coherent_feedback_entanglement_degradation` in `submission/Solution.lean`).  
**Scope:** Continuous-time Markovian linear bosonic input-output networks (ordinary Hudson–Parthasarathy / Gough–James SLH framework with scalar unitary scattering) with $k \ge 1$ plant modes, an arbitrary finite number $m \ge 0$ of auxiliary controller modes, time-dependent at-most-quadratic Hamiltonians, affine-linear field couplings, arbitrary well-posed zero-delay coherent-feedback loops, Gaussian initial controller state and Gaussian white-noise (independent-increment) external input fields independent of the initial storage modes, integrable reduced drift and diffusion, and uniform phase-insensitive Markovian Gaussian noise from $N = k + m$ independent, inaccessible local baths on all storage modes.

**Exact Scope of Proved Capacity Comparisons:**
- **Proved direct capacity comparisons** $\mathcal{C}(\Phi_T) \le \mathcal{C}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$ and arbitrary (Gaussian or non-Gaussian) inputs:
  1. **All $k \ge 1$** under **pure loss** ($\gamma_- > 0, \gamma_+ = 0$) and **pure amplification** ($\gamma_- = 0, \gamma_+ > 0$) (Corollary 1);
  2. **Single-mode ($k = 1$)** under **all** phase-insensitive noise regimes ($\gamma_-, \gamma_+ \ge 0$, $\sigma = \gamma_- + \gamma_+ > 0$: pure loss, thermal loss, classical additive noise, and pure or thermal amplification) (Theorem 3);
  3. **All $k \ge 1$ and all $(\gamma_-, \gamma_+)$** in the **antidegradable / zero-capacity regime** $g(T) \le 1/2$ ($Q(\Phi_T) = 0 \le Q(\mathcal{E}_{\text{direct}, T}^{\otimes k})$, Theorem 2(5)) and the **entanglement-breaking regime** $T \ge T_{\text{EB}}$ ($Q = Q_2 = P = P_2 = 0$, Theorem 1(2)).
- **Proved for all $k \ge 1$, all $(\gamma_-, \gamma_+)$, and all $T > 0$:** Universal bilateral sandwich factorization (Theorem 1), exact single-mode Niset–Fiurášek–Cerf entanglement degradation $D[\Phi_T] \ge D[\mathcal{E}_{\text{direct}, T}]$, exact multimode Gaussian and non-Gaussian logarithmic negativity bound $E_N((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})) \le E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$, and exact Holevo–Werner transpose-capacity bound $Q(\Phi_T) \le Q_\varepsilon(\Phi_T) \le Q_\Theta(\Phi_T) \le Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (Theorem 2).
- **Remaining open case (reason for partial-progress status on the full open problem):** The direct quantum-capacity comparison $Q(\Phi_T) \le Q(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (and likewise $Q_2, P, P_2$) for **$k \ge 2$ plant modes** when **both noise rates are strictly positive ($\gamma_- > 0$ and $\gamma_+ > 0$)** and **$g(T) > 1/2$** (Section 8.3).

---

## 1. Setup, Conventions, and Summary of Main Results

### 1.1 Canonical Bosonic Phase Space and Gaussian Channels

Consider $N = k + m$ bosonic storage modes partitioned into $k \ge 1$ plant modes ($P$) and $m \ge 0$ auxiliary controller modes ($C$). Collect the canonical quadrature operators into the column vector
$$R = (q_1, p_1, \dots, q_N, p_N)^T = \begin{pmatrix} R_P \\ R_C \end{pmatrix},$$
with $\hbar = 1$, annihilation operators $a_j = (q_j + i p_j)/\sqrt{2}$, creation operators $a_j^\dagger = (q_j - i p_j)/\sqrt{2}$, and canonical commutation relations (CCR)
$$[R_j, R_\ell] = i \Omega_{j\ell}, \qquad \Omega = \Omega_N := \bigoplus_{j=1}^N \Omega_1 = \Omega_P \oplus \Omega_C, \qquad \Omega_1 := \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}.$$
Note that $\Omega^T = -\Omega$, $\Omega^2 = -I_{2N}$, and $i\Omega$ is Hermitian with eigenvalues $\pm 1$ (each of multiplicity $N$).

For any $n$-mode quantum state $\rho$ with finite second moments, its first-moment vector $d \in \mathbb{R}^{2n}$ and quantum covariance matrix (QCM) $V \in \mathbb{R}^{2n \times 2n}$ are
$$d_j := \operatorname{Tr}(\rho R_j), \qquad V_{j\ell} := \operatorname{Tr}\!\big(\rho \{R_j - d_j, R_\ell - d_\ell\}\big).$$
In this convention (matching Niset–Fiurášek–Cerf [NFC09] and Ahmed–Smith [AS26]):
- The vacuum state $|0\rangle^{\otimes n}$ has $d = 0$ and $V = I_{2n}$.
- The Robertson–Schrödinger uncertainty relation is $V \ge i \Omega_n$ (equivalently $V + i\Omega_n \ge 0$, or $V - i\Omega_n \ge 0$ by entrywise complex conjugation since $V$ is real symmetric).
- The quantum characteristic function $\chi_\rho(\xi) := \operatorname{Tr}(\rho e^{i \xi^T R})$ of a Gaussian state with $(d, V)$ is $\chi_\rho(\xi) = \exp\!\big(i d^T \xi - \frac{1}{4} \xi^T V \xi\big)$.

A $k$-mode bosonic Gaussian channel $\Phi$ acts on characteristic functions by
$$\chi_{\Phi(\rho)}(\xi) = \chi_\rho(X^T \xi)\, \exp\!\Big(i c^T \xi - \frac{1}{4}\xi^T Y \xi\Big), \qquad X \in \mathbb{R}^{2k\times 2k},\; Y = Y^T \in \mathbb{R}^{2k\times 2k},\; c \in \mathbb{R}^{2k},$$
equivalently on moments by $(d, V) \mapsto (X d + c, \; X V X^T + Y)$. By the quasi-free complete positivity criterion (Holevo–Werner [HW01]), the triple $(X, Y, c)$ defines a completely positive trace-preserving (CPTP) Gaussian channel if and only if
$$Y + i \Omega_k - i X \Omega_k X^T \ge 0 \quad \Longleftrightarrow \quad Y - i \Omega_k + i X \Omega_k X^T \ge 0.$$
Key canonical channels on a single mode ($k = 1$):
- **Gaussian unitary** $\mathcal{U}_{S, c}$: $X = S \in \mathrm{Sp}(2k, \mathbb{R})$ (meaning $S \Omega_k S^T = \Omega_k$), $Y = 0$, displacement $c \in \mathbb{R}^{2k}$.
- **Pure-loss attenuation channel** $\mathcal{A}_\eta$ ($\eta \in (0, 1]$): $X = \sqrt{\eta}\, I_2$, $Y = (1 - \eta) I_2$, $c = 0$.
- **Pure quantum-limited amplifier** $\mathcal{B}_G$ ($G \ge 1$): $X = \sqrt{G}\, I_2$, $Y = (G - 1) I_2$, $c = 0$.

### 1.2 Uniform Markovian Mode Noise from Independent Inaccessible Baths and Direct Unassisted Evolution

Every storage mode $j \in \{1, \dots, N\}$ (both the $k$ plant modes and all $m$ controller modes) couples to its own **independent, inaccessible (unmonitored and unrouted) local Markovian Gaussian bath**—statistically independent across modes, independent of the external propagating input fields and of the initial storage state, and inaccessible to the coherent-feedback network—producing the uniform phase-insensitive Lindblad generator
$$\mathcal{L}_{\text{noise}}(\rho) = \gamma_- \sum_{j=1}^N \mathcal{D}[a_j](\rho) + \gamma_+ \sum_{j=1}^N \mathcal{D}[a_j^\dagger](\rho), \qquad \mathcal{D}[L](\rho) := L \rho L^\dagger - \frac{1}{2}\{L^\dagger L, \rho\},$$
where $\gamma_-, \gamma_+ \ge 0$ and we define the total noise rate and net damping rate
$$\sigma := \gamma_- + \gamma_+ > 0, \qquad \delta := \gamma_- - \gamma_+ \in [-\sigma, \sigma].$$
This single parameterization unifies all four canonical Markovian Gaussian noise models:
1. **Pure loss** ($\bar{n} = 0$): $\gamma_- = \gamma > 0$, $\gamma_+ = 0$ ($\delta = \sigma = \gamma$).
2. **Thermal loss** ($\bar{n} > 0$): $\gamma_- = \gamma(\bar{n}+1)$, $\gamma_+ = \gamma\bar{n}$ ($\delta = \gamma > 0$, $\sigma = \gamma(2\bar{n}+1)$).
3. **Classical additive Gaussian noise**: $\gamma_- = \gamma_+ = \kappa > 0$ ($\delta = 0$, $\sigma = 2\kappa$).
4. **Pure or thermal quantum amplification**: $\gamma_+ > \gamma_- \ge 0$ ($\delta < 0$).

Under unassisted direct evolution $\dot{\rho} = \mathcal{L}_{\text{noise}}(\rho)$ for duration $T > 0$, the $k$ plant modes evolve independently under $\mathcal{E}_{\text{direct}, T}^{\otimes k}$, where the single-mode channel $\mathcal{E}_{\text{direct}, T}$ has parameters $X_{\text{dir}}(T) = \sqrt{\eta_0(T)}\, I_2$, $Y_{\text{dir}}(T) = y_0(T)\, I_2$, $c_{\text{dir}} = 0$, with
$$\eta_0(T) := e^{-\delta T}, \qquad y_0(T) := \begin{cases} \dfrac{\sigma}{\delta}\big(1 - e^{-\delta T}\big), & \delta \neq 0, \\[6pt] 2\kappa T, & \delta = 0. \end{cases}$$

Define the three universal scalar functions of $(T, \gamma_-, \gamma_+)$:
$$g(T) := \begin{cases} \max\!\left(0,\, \dfrac{\gamma_- e^{-\delta T} - \gamma_+}{\delta}\right), & \delta \neq 0, \\[8pt] \max(0,\, 1 - \kappa T), & \delta = 0, \end{cases} \qquad h(T) := e^{\delta T} g(T) = \begin{cases} \max\!\left(0,\, \dfrac{\gamma_- - \gamma_+ e^{\delta T}}{\delta}\right), & \delta \neq 0, \\[8pt] \max(0,\, 1 - \kappa T), & \delta = 0, \end{cases}$$
$$p_{\text{direct}}(T) := \begin{cases} \min\!\left(1,\, \dfrac{\sigma}{\delta}\tanh\!\left(\dfrac{\delta T}{2}\right)\right), & \delta \neq 0, \\[8pt] \min(1,\, \kappa T), & \delta = 0, \end{cases}$$
and the entanglement-breaking threshold time
$$T_{\text{EB}} := \inf\{T > 0 : g(T) = 0\} = \begin{cases} +\infty, & \gamma_- \gamma_+ = 0, \\[4pt] \dfrac{1}{\delta}\ln\!\left(\dfrac{\gamma_-}{\gamma_+}\right), & \gamma_-, \gamma_+ > 0,\; \delta \neq 0, \\[6pt] \dfrac{1}{\kappa}, & \gamma_- = \gamma_+ = \kappa > 0. \end{cases}$$

**Elementary Scalar Identities (verified for all $\gamma_-, \gamma_+ \ge 0$, $\sigma > 0$, and $0 < T < T_{\text{EB}}$):**
1. $0 < g(T) \le 1$, $0 < h(T) \le 1$, and $g(T) / h(T) = e^{-\delta T} = \eta_0(T)$. In particular, $g(T) = \eta_0(T) h(T) \le \eta_0(T)$.
2. $y_0(T) = 1 + \eta_0(T) - 2 g(T) = 1 + \eta_0(T) - 2 \eta_0(T) h(T)$.
3. The direct channel factorizes exactly as
   $$\mathcal{E}_{\text{direct}, T} = \mathcal{A}_{g(T)} \circ \mathcal{B}_{1/h(T)},$$
   since $\sqrt{g/h} = \sqrt{\eta_0}$ and $g(1/h - 1) + (1 - g) = \eta_0 + 1 - 2 g = y_0$.
4. $p_{\text{direct}}(T) = \dfrac{y_0(T)}{1 + \eta_0(T)} = 1 - \dfrac{2 g(T) h(T)}{g(T) + h(T)} \in (0, 1)$, and $p_{\text{direct}}(T) = 1$ for $T \ge T_{\text{EB}}$.
5. The Niset–Fiurášek–Cerf entanglement degradation [NFC09, Eq. (5)] of $\mathcal{E}_{\text{direct}, T}$ is $D[\mathcal{E}_{\text{direct}, T}] = \min\!\left\{\frac{y_0(T)^2}{(1 + \eta_0(T))^2}, 1\right\} = p_{\text{direct}}(T)^2$.

### 1.3 Summary Table of Proved No-Go Results (Partial Progress Scope)

Let $\Phi_T$ denote the effective reduced $k$-mode plant channel at time $T > 0$ produced by any Markovian linear bosonic SLH coherent-feedback network satisfying Lemma 1 (ordinary unitary scattering, arbitrary $m \ge 0$ controller modes, arbitrary time-dependent quadratic Hamiltonians and affine-linear port couplings, arbitrary well-posed zero-delay feedback loops, Gaussian initial controller state, white-noise Gaussian input fields independent of the initial storage modes, integrable reduced drift and diffusion, and uniform mode noise $\mathcal{L}_{\text{noise}}$ from independent inaccessible local baths).

| Noise Regime | Plant Modes | Proved Channel Structure & Capacity / Degradation Comparisons (Arbitrary Gaussian or Non-Gaussian Inputs) | Direct $Q(\Phi_T) \le Q(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ Status |
|---|---|---|---|
| **Pure loss** ($\gamma_- = \gamma > 0, \gamma_+ = 0$) | **All $k \ge 1$** | $\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{e^{-\gamma T}}^{\otimes k} \circ \mathcal{N}_T$. Exact no-go for $Q, Q_2, P, P_2, Q_\Theta, E_N^{\max}$, and ($k=1$) $D[\Phi_T]$. $Q(\Phi_T) = 0$ for $T \ge \frac{\ln 2}{\gamma}$. | **Proved** (Corollary 1) |
| **Pure amplifier** ($\gamma_- = 0, \gamma_+ = \gamma > 0$) | **All $k \ge 1$** | $\Phi_T = \mathcal{M}_T \circ \mathcal{B}_{e^{\gamma T}}^{\otimes k} \circ \mathcal{V}_T$. Exact no-go for $Q, Q_2, P, P_2, Q_\Theta, E_N^{\max}$, and ($k=1$) $D[\Phi_T]$. | **Proved** (Corollary 1) |
| **Thermal loss ($\bar{n} > 0$), additive noise, thermal amp** | **$k = 1$** | Exact direct factorization: $\Phi_T = \mathcal{U}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{N}_T$ ($\tau \ge \eta_0$), $\Phi_T = \mathcal{M}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{V}_T$ ($0 < \tau \le \eta_0$), or EB ($\tau \le 0$ or $T \ge T_{\text{EB}}$). Exact no-go for $Q, Q_2, P, P_2, Q_\Theta, E_N^{\max}, D[\Phi_T]$. | **Proved** (Theorem 3) |
| **Thermal loss ($\bar{n} > 0$), additive noise, thermal amp** | **$k \ge 2$** | Universal bilateral sandwich $\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T$ ($0 < T < T_{\text{EB}}$); exact EB ($T \ge T_{\text{EB}}$); exact $Q(\Phi_T) = 0$ for $g(T) \le 1/2$; exact multimode $E_N \le E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (all states) and $Q_\Theta(\Phi_T) \le Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})$. | **Proved** for $g(T) \le 1/2$ and $T \ge T_{\text{EB}}$; **Open** for $g(T) > 1/2$ (Section 8.3) |

---

## 2. Exact Reduction of Linear Bosonic SLH Coherent-Feedback Networks

**Lemma 1 (Ordinary SLH Feedback Reduction to Gaussian GKSL Covariance Dynamics).**  
*Consider a continuous-time Markovian linear bosonic input-output network on $N = k + m$ storage modes (in the ordinary Hudson–Parthasarathy / Gough–James SLH formalism [GJ09a, GJ09b, Yam14]) assembled from finitely many components via concatenation, series connections, and arbitrary well-posed zero-delay coherent-feedback loops. Assume that on $[0, T]$:*
1. *Component Hamiltonians are at most quadratic in $R$, $H_{\text{comp}}(\tau) = \frac{1}{2} R^T G_{\text{comp}}(\tau) R + f_{\text{comp}}(\tau)^T R$ ($G_{\text{comp}}(\tau) = G_{\text{comp}}(\tau)^T \in \mathbb{R}^{2N\times 2N}$).*
2. *Component field couplings are affine-linear in $R$, $L_j(\tau) = c_j(\tau)^T R + \ell_j(\tau)$ ($c_j(\tau) \in \mathbb{C}^{2N}, \ell_j(\tau) \in \mathbb{C}$).*
3. *Scattering matrices $S(\tau)$ on the propagating field ports are scalar (c-number) unitary matrices (ordinary SLH scattering), and all internal zero-delay feedback loops satisfy the Gough–James well-posedness condition that $\eta - S_{ii}(\tau)$ is invertible for every $\tau \in [0, T]$.*
4. *External propagating input fields are in a Gaussian white-noise (delta-correlated, independent-increment) state with instantaneous quadrature covariance matrix $\Sigma_{\text{ext}}(\tau) \ge i\Omega_{\text{ext}}$ (covering vacuum, coherent, thermal, squeezed, and port-correlated white-noise fields), prepared in a product state statistically independent of the initial joint plant–controller storage state $\rho_P(0) \otimes \rho_C(0)$, where the initial controller state $\rho_C(0)$ is Gaussian with QCM $V_C(0) \ge i\Omega_C$.*
5. *Every storage mode $j = 1, \dots, N$ additionally couples to its own independent, inaccessible (unmonitored and unrouted) local Markovian Gaussian bath—independent across modes, independent of the external input fields and of the initial storage state, and inaccessible to the coherent-feedback loop—generating the uniform mode noise $\mathcal{L}_{\text{noise}}$.*
6. *All component coefficients are measurable and the resulting reduced network drift $A_{\text{net}}(\cdot)$, diffusion $D_{\text{net}}(\cdot)$, and mean-drift vector $f_{\text{net}}(\cdot)$—and hence the total reduced drift $A(\cdot) = A_{\text{net}}(\cdot) - \frac{\delta}{2} I_{2N}$ and diffusion $D(\cdot) = D_{\text{net}}(\cdot) + \sigma I_{2N}$—are Lebesgue integrable on $[0, T]$ ($A, D, f_{\text{net}} \in L^1([0, T])$). (In particular, this holds automatically whenever the component coefficients $(S, L, G_{\text{comp}}, f_{\text{comp}}, \Sigma_{\text{ext}})$ are measurable and bounded on $[0, T]$—e.g., piecewise continuous—and $\|(\eta - S_{ii}(\cdot))^{-1}\|$ is uniformly bounded on $[0, T]$.)*

*Then after eliminating all internal feedback loops and tracing out the external propagating fields and independent inaccessible local baths:*
- *(a) The joint $N$-mode state evolves under a time-dependent Gaussian Lindblad master equation whose QCM $V(\tau)$ is absolutely continuous on $[0, T]$ and satisfies the linear matrix differential equation for almost every $\tau \in [0, T]$,*
  $$\dot{V}(\tau) = A(\tau) V(\tau) + V(\tau) A(\tau)^T + D(\tau), \tag{2.1}$$
  *where*
  $$A(\tau) = A_{\text{net}}(\tau) - \frac{\delta}{2} I_{2N}, \qquad D(\tau) = D_{\text{net}}(\tau) + \sigma I_{2N}, \tag{2.2}$$
  *and the network generator matrices $(A_{\text{net}}(\tau), D_{\text{net}}(\tau))$ satisfy the Hermitian positive-semidefiniteness conditions*
  $$P_{\text{net}}(\tau) := D_{\text{net}}(\tau) + i\big(A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T\big) \ge 0, \qquad \overline{P_{\text{net}}(\tau)} := D_{\text{net}}(\tau) - i\big(A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T\big) \ge 0. \tag{2.3}$$
- *(b) Let $X(t, s) \in \mathbb{R}^{2N\times 2N}$ be the unique absolutely continuous (Carathéodory) fundamental propagator solving $\partial_t X(t, s) = A(t) X(t, s)$ a.e. with $X(s, s) = I_{2N}$ (hence $\partial_s X(t, s) = -X(t, s) A(s)$ a.e. and $\det X(t, s) = \exp\!\big(\int_s^t \operatorname{tr} A(u)\,du\big) > 0$), and abbreviate $X(T) := X(T, 0)$. Define*
  $$Y(T) := \int_0^T X(T, \tau) D(\tau) X(T, \tau)^T\, d\tau > 0. \tag{2.4}$$
  *Partitioning $X(T) = \begin{pmatrix} X_P & X_{PC} \\ X_{CP} & X_C \end{pmatrix}$ and $Y(T) = \begin{pmatrix} Y_{PP} & Y_{PC} \\ Y_{PC}^T & Y_{CC} \end{pmatrix}$ along $P \oplus C$, the effective reduced channel $\Phi_T(\rho_P) := \operatorname{Tr}_C\big[\mathcal{E}_{0 \to T}(\rho_P \otimes \rho_C(0))\big]$ on the $k$ plant modes is an exact $k$-mode Gaussian channel with parameters*
  $$X_P(T) = X_{PP}, \qquad Y_P(T) = Y_{PP} + X_{PC} V_C(0) X_{PC}^T > 0, \tag{2.5}$$
  *and some state-independent displacement vector $c_P(T) \in \mathbb{R}^{2k}$.*

*Remark.* Ordinary unitary-scattering SLH already includes arbitrary intra-network active squeezing and parametric amplification (via general real symmetric $G_{\text{comp}}(\tau)$ and general affine-linear port couplings $L_j(\tau)$ mixing $a$ and $a^\dagger$) as well as arbitrary squeezed white-noise external input fields ($\Sigma_{\text{ext}}(\tau) \ge i\Omega_{\text{ext}}$). Moreover, Lemma 2 and Theorems 1–3 below depend solely on the integrable reduced Gaussian GKSL covariance dynamics (2.1)–(2.3), while Lemma 1 itself is restricted to ordinary unitary-scattering SLH networks.

**Proof.**
By Gough–James [GJ09b, Lemma 16 & Section 5], eliminating all internal zero-delay feedback edges with adjacency matrix $\eta$ for ordinary unitary scattering $S(\tau)$ produces a single reduced SLH triple $(S^{\text{red}}, L^{\text{red}}, H^{\text{red}})$ on the external ports:
$$S^{\text{red}} = S_{ee} + S_{ei}(\eta - S_{ii})^{-1} S_{ie}, \qquad L^{\text{red}} = L_e + S_{ei}(\eta - S_{ii})^{-1} L_i,$$
$$H^{\text{red}} = H_{\text{comp}} + \sum_{j \in \{i, e\}} \operatorname{Im}\!\Big(L_j^\dagger S_{ji}(\eta - S_{ii})^{-1} L_i\Big).$$
Because $S(\tau)$ has scalar unitary entries and $L(\tau)$ is affine-linear in $R$, $S^{\text{red}}(\tau)$ remains a scalar unitary matrix, $L^{\text{red}}(\tau)$ remains affine-linear in $R$, and every quadratic form $L_j^\dagger M L_i$ is at most quadratic in $R$, so $H^{\text{red}}(\tau)$ remains at most quadratic in $R$.

Let $dW_{\text{ext}}$ denote the vector of external white-noise field quadrature increments with $[dW_{\text{ext}}, dW_{\text{ext}}^T] = i \Omega_{\text{ext}}\, dt$ and symmetric Itô covariance $\langle\{dW_{\text{ext}} - \langle dW_{\text{ext}}\rangle, (dW_{\text{ext}} - \langle dW_{\text{ext}}\rangle)^T\}\rangle = \Sigma_{\text{ext}}(\tau)\, dt$, where $\Sigma_{\text{ext}}(\tau) \ge i\Omega_{\text{ext}}$ by the Heisenberg uncertainty principle for the external Gaussian field state, and $dW_{\text{ext}}$ is independent of the initial storage state $\rho_P(0) \otimes \rho_C(0)$ and of the local inaccessible noise baths. In the Heisenberg picture (prior to adding the local inaccessible baths $\mathcal{L}_{\text{noise}}$), the reduced linear QSDE takes the form (cf. [Yam14, Eq. (12)])
$$dR = \big(A_{\text{net}}(\tau) R + f_{\text{net}}(\tau)\big)\, d\tau + B_{\text{net}}(\tau)\, dW_{\text{ext}},$$
where $A_{\text{net}}(\tau) \in \mathbb{R}^{2N\times 2N}$, $f_{\text{net}}(\tau) \in \mathbb{R}^{2N}$, and $B_{\text{net}}(\tau) \in \mathbb{R}^{2N\times 2n_{\text{ext}}}$. Because the joint system-field evolution is unitary, the storage-mode CCR $[R(\tau), R(\tau)^T] = i\Omega$ is preserved identically in time. Applying the quantum Itô rule to $d(R R^T - (R R^T)^T) = 0$ yields the physical realizability identity
$$A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T + B_{\text{net}}(\tau)\Omega_{\text{ext}} B_{\text{net}}(\tau)^T = 0.$$
Meanwhile, the symmetric covariance drift contributed by the external fields is $D_{\text{net}}(\tau) = B_{\text{net}}(\tau) \Sigma_{\text{ext}}(\tau) B_{\text{net}}(\tau)^T$. Combining these two equations immediately yields
$$P_{\text{net}}(\tau) = D_{\text{net}}(\tau) + i\big(A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T\big) = B_{\text{net}}(\tau)\big(\Sigma_{\text{ext}}(\tau) - i\Omega_{\text{ext}}\big) B_{\text{net}}(\tau)^T \ge 0,$$
since $\Sigma_{\text{ext}}(\tau) - i\Omega_{\text{ext}} \ge 0$. Entrywise complex conjugation of this real-plus-imaginary Hermitian PSD matrix gives $\overline{P_{\text{net}}(\tau)} \ge 0$. (Equivalently, in direct GKSL form with vacuum fields and jump operators $L_\alpha = c_\alpha^T R + \ell_\alpha$, one computes $A_{\text{net}} = \Omega G_{\text{net}} - \Omega \sum_\alpha \operatorname{Im}(c_\alpha c_\alpha^\dagger)$ and $D_{\text{net}} = 2 \sum_\alpha \Omega \operatorname{Re}(c_\alpha c_\alpha^\dagger) \Omega^T$, giving $P_{\text{net}} = 2 \sum_\alpha (\Omega c_\alpha)(\Omega c_\alpha)^\dagger \ge 0$.)

Adding the $N$ independent inaccessible local baths generating $\mathcal{L}_{\text{noise}} = \gamma_- \sum_{j=1}^N \mathcal{D}[a_j] + \gamma_+ \sum_{j=1}^N \mathcal{D}[a_j^\dagger]$ contributes
$$A_{\text{noise}} = -\frac{\gamma_- - \gamma_+}{2} I_{2N} = -\frac{\delta}{2} I_{2N}, \qquad D_{\text{noise}} = (\gamma_- + \gamma_+) I_{2N} = \sigma I_{2N}.$$
Indeed, for $L = \sqrt{\gamma_\pm}(q \mp ip)/\sqrt{2}$, $c = \sqrt{\gamma_\pm/2}(1, \mp i)^T$ has $\operatorname{Re}(c c^\dagger) = \frac{\gamma_\pm}{2} I_2$ and $\operatorname{Im}(c c^\dagger) = \pm \frac{\gamma_\pm}{2} \Omega_1$, so $-\Omega_1 \operatorname{Im}(c c^\dagger) = \pm \frac{\gamma_\pm}{2} I_2$ and $2\Omega_1 \operatorname{Re}(c c^\dagger)\Omega_1^T = \gamma_\pm I_2$. Thus $(A, D)$ satisfies (2.2). Since $A, D \in L^1([0, T])$, the linear Carathéodory ODE has a unique absolutely continuous fundamental matrix $X(t, s)$ on $[0, T]^2$ (continuous, hence bounded, with $\det X(t, s) = \exp\!\big(\int_s^t \operatorname{tr} A(u)\,du\big) > 0$), so $X(T, \cdot) D(\cdot) X(T, \cdot)^T \in L^1([0, T])$ and variation of constants yields $V(T) = X(T) V(0) X(T)^T + Y(T)$ with finite $Y(T)$ in (2.4). Since $D(\tau) = D_{\text{net}}(\tau) + \sigma I_{2N} \ge \sigma I_{2N} > 0$ and $X(T, \tau)$ is continuous and invertible on $[0, T]$, $Y(T) > 0$ strictly for every $T > 0$.

Finally, because the external white input fields and inaccessible local baths are independent of the initial storage state $\rho(0)$ and the full $N$-mode evolution $\mathcal{E}_{0 \to T}$ is generated by a quadratic/linear Gaussian master equation with integrable coefficients, it is a Gaussian channel mapping $\chi_{\rho(0)}(\xi) \mapsto \chi_{\rho(0)}(X(T)^T \xi) \exp\!\big(i c(T)^T \xi - \frac{1}{4}\xi^T Y(T)\xi\big)$ on all states $\rho(0)$ (Gaussian or non-Gaussian). Evaluating on $\rho(0) = \rho_P \otimes \rho_C(0)$ with Gaussian $\rho_C(0)$ (mean $d_C(0)$, QCM $V_C(0)$) and setting $\xi = (\xi_P, 0)^T$ (which implements $\operatorname{Tr}_C$) gives
$$\chi_{\Phi_T(\rho_P)}(\xi_P) = \chi_{\rho_P}(X_{PP}^T \xi_P)\, \exp\!\Big(i (c_P^{\text{raw}} + X_{PC} d_C(0))^T \xi_P - \frac{1}{4}\xi_P^T \big(Y_{PP} + X_{PC} V_C(0) X_{PC}^T\big)\xi_P\Big),$$
establishing (2.5) and $Y_P(T) \ge Y_{PP}(T) > 0$. $\square$

---

## 3. Three Core Lemmas

### Lemma 2 (Master Continuous-Time Symplectic Integral Identity)

*Let $(A(\tau), D(\tau))$ and $X(T, \tau)$ be as in Lemma 1 (with $A, D \in L^1([0, T])$), and let $w : [0, T] \to \mathbb{R}$ be any absolutely continuous (e.g., piecewise-$C^1$) scalar function. Then*
$$w(T) i\Omega - w(0) X(T) i\Omega X(T)^T = \int_0^T X(T, \tau) \Big[ -w(\tau)\, i\big(A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T\big) + \big(\dot{w}(\tau) + \delta w(\tau)\big) i\Omega \Big] X(T, \tau)^T\, d\tau. \tag{3.1}$$

**Proof.** Since $w(\cdot)$ and $X(T, \cdot)$ are absolutely continuous on $[0, T]$, the product $F(\tau) := w(\tau)\, X(T, \tau)\, i\Omega\, X(T, \tau)^T$ is absolutely continuous on $[0, T]$. Using $\partial_\tau X(T, \tau) = -X(T, \tau) A(\tau)$ a.e. and $A(\tau)\Omega + \Omega A(\tau)^T = A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T - \delta\Omega$, we obtain for almost every $\tau \in [0, T]$:
$$\begin{aligned}
\frac{dF}{d\tau} &= X(T, \tau)\Big[ \dot{w}(\tau) i\Omega - w(\tau) i\big(A(\tau)\Omega + \Omega A(\tau)^T\big) \Big] X(T, \tau)^T \\
&= X(T, \tau)\Big[ -w(\tau) i\big(A_{\text{net}}(\tau)\Omega + \Omega A_{\text{net}}(\tau)^T\big) + \big(\dot{w}(\tau) + \delta w(\tau)\big) i\Omega \Big] X(T, \tau)^T.
\end{aligned}$$
Integrating from $\tau = 0$ to $\tau = T$ by the Lebesgue Fundamental Theorem of Calculus with $X(T, T) = I_{2N}$ and $X(T, 0) = X(T)$ gives (3.1). $\square$

---

### Lemma 3 (Schur-Complement Controller Elimination with Explicit PSD Remainder)

*Let $\Delta = \begin{pmatrix} \Delta_{PP} & \Delta_{PC} \\ \Delta_{PC}^T & \Delta_{CC} \end{pmatrix} \in \mathbb{R}^{2N\times 2N}$ be a real symmetric matrix satisfying $\Delta \ge i(\Omega_P \oplus \Omega_C)$, and let $V_C \in \mathbb{R}^{2m\times 2m}$ be a real symmetric matrix satisfying $V_C \ge i\Omega_C$. Then:*
1. *$\Delta_{CC} + V_C > 0$ is strictly positive definite (hence invertible).*
2. *The Schur complement $\tilde{\Delta}_P := \Delta_{PP} - \Delta_{PC}(\Delta_{CC} + V_C)^{-1}\Delta_{PC}^T \in \mathbb{R}^{2k\times 2k}$ is real symmetric, satisfies $\tilde{\Delta}_P \ge i\Omega_P$ (hence $\tilde{\Delta}_P > 0$), and for all matrices $X_P \in \mathbb{R}^{2k\times 2k}$, $X_{PC} \in \mathbb{R}^{2k\times 2m}$ (with no invertibility assumption on $X_P$) obeys the exact decomposition*
   $$\begin{pmatrix} X_P & X_{PC} \end{pmatrix} \begin{pmatrix} \Delta_{PP} & \Delta_{PC} \\ \Delta_{PC}^T & \Delta_{CC} + V_C \end{pmatrix} \begin{pmatrix} X_P^T \\ X_{PC}^T \end{pmatrix} = X_P \tilde{\Delta}_P X_P^T + R_{\text{Schur}} \ge X_P \tilde{\Delta}_P X_P^T, \tag{3.2}$$
   *where the Schur-complement remainder*
   $$R_{\text{Schur}} := \big(X_P \Delta_{PC}(\Delta_{CC} + V_C)^{-1} + X_{PC}\big)(\Delta_{CC} + V_C)\big(X_P \Delta_{PC}(\Delta_{CC} + V_C)^{-1} + X_{PC}\big)^T \in \mathbb{R}^{2k \times 2k}$$
   *is real symmetric and positive semidefinite ($R_{\text{Schur}} \ge 0$).*

**Proof.**
First, any real symmetric $M \in \mathbb{R}^{2n\times 2n}$ satisfying $M \ge i\Omega_n$ is strictly positive definite: if $M v = 0$ for some $v \in \mathbb{R}^{2n}$, then for every $w \in \mathbb{R}^{2n}$ and $s \in \mathbb{R}$,
$$0 \le (s v + i w)^\dagger (M - i\Omega_n)(s v + i w) = w^T M w - 2 s\, v^T \Omega_n w,$$
which forces $v^T \Omega_n w = 0$ for all $w$, hence $\Omega_n v = 0$ and $v = 0$. Since $\Delta_{CC} \ge i\Omega_C$ and $V_C \ge i\Omega_C$, both $\Delta_{CC} > 0$ and $V_C > 0$, proving (1).

For (2), define $Q := \Delta + (0_{2k} \oplus V_C)$. By block congruence,
$$Q = \begin{pmatrix} \tilde{\Delta}_P & 0 \\ 0 & 0 \end{pmatrix} + \begin{pmatrix} \Delta_{PC}(\Delta_{CC} + V_C)^{-1} \\ I_{2m} \end{pmatrix} (\Delta_{CC} + V_C) \begin{pmatrix} (\Delta_{CC} + V_C)^{-1} \Delta_{PC}^T & I_{2m} \end{pmatrix},$$
and conjugating by $\begin{pmatrix} X_P & X_{PC} \end{pmatrix}$ yields the exact identity (3.2) with real symmetric $R_{\text{Schur}} \ge 0$ (since $\Delta_{CC} + V_C > 0$). Finally, because $V_C$ is real symmetric, $V_C \ge i\Omega_C$ implies $V_C \ge -i\Omega_C$ by entrywise complex conjugation. Adding $\Delta \ge i\Omega_P \oplus i\Omega_C$ and $0_{2k} \oplus V_C \ge 0_{2k} \oplus (-i\Omega_C)$ cancels the $C$-block symplectic forms identically:
$$Q - (i\Omega_P \oplus 0_{2m}) = \begin{pmatrix} \Delta_{PP} - i\Omega_P & \Delta_{PC} \\ \Delta_{PC}^T & \Delta_{CC} + V_C \end{pmatrix} \ge 0.$$
Since $\Delta_{CC} + V_C > 0$, the Hermitian Schur-complement criterion implies $\tilde{\Delta}_P - i\Omega_P \ge 0$. $\square$

---

### Lemma 4 (Explicit Measure-and-Prepare / Entanglement-Breaking Criterion for Arbitrary $X_P$)

*Let $\Phi$ be a $k$-mode Gaussian channel with parameters $(X_P, Y_P, c_P)$. Suppose $Y_P = Y_1 + Y_2$ for real symmetric matrices $Y_1, Y_2$ satisfying $Y_1 \ge i\Omega_P$ and $Y_2 \ge i X_P \Omega_P X_P^T$. Then $\Phi$ is entanglement-breaking (an explicit Gaussian measure-and-prepare channel), even if $X_P$ or $Y_2$ is singular.*

**Proof.**
Let $K := X_P \Omega_P X_P^T$ (real skew-symmetric). Since $Y_2 = Y_2^T \ge i K$, $Y_2 \ge 0$ and $\ker(Y_2) \subseteq \ker(K)$ (by the same $s v + i w$ test as in Lemma 3). Let $U := \operatorname{Ran}(Y_2) = (\ker Y_2)^\perp$; then $Y_2|_U > 0$ and $K$ maps $U \to U$ while vanishing on $U^\perp$. The real skew-symmetric operator $\tilde{K} := Y_2|_U^{-1/2} K|_U Y_2|_U^{-1/2}$ on $U$ satisfies $I_U \ge i\tilde{K}$, so its real Schur normal form in an orthonormal basis of $U$ is $\tilde{K} = \bigoplus_{r=1}^s \lambda_r \Omega_1 \oplus 0$ with $0 < \lambda_r \le 1$ and $s \le k$.

Introduce $s$ auxiliary bosonic modes initialized in the vacuum state $|0\rangle^{\otimes s}$ (QCM $I_{2s}$) with quadrature vector $R_{\text{anc}}$, and define $C : \mathbb{R}^{2s} \to U \subset \mathbb{R}^{2k}$ by mapping the $r$-th ancilla pair via $Y_2|_U^{1/2}$ composed with $\sqrt{\lambda_r}\operatorname{diag}(1, -1)$ onto the $r$-th $2 \times 2$ block of $\tilde{K}$. Then:
$$C \Omega_s C^T = -Y_2|_U^{1/2} \tilde{K} Y_2|_U^{1/2} = -K = -X_P \Omega_P X_P^T, \qquad C C^T = Y_2|_U^{1/2}\!\left(\bigoplus_{r=1}^s \lambda_r I_2 \oplus 0\right)\!Y_2|_U^{1/2} \le Y_2.$$
Consequently, the $2k$ self-adjoint operators $Z := X_P R_{\text{in}} + C R_{\text{anc}}$ mutually commute ($[Z, Z^T] = i(X_P \Omega_P X_P^T + C \Omega_s C^T) = 0$) and admit a joint spectral measurement yielding a real outcome $z \in \mathbb{R}^{2k}$ with characteristic function $\mathbb{E}[e^{i \xi^T Z}] = \chi_\rho(X_P^T \xi) e^{-\frac{1}{4}\xi^T C C^T \xi}$. Adding an independent classical Gaussian random vector $\xi_{\text{cl}} \sim \mathcal{N}\!\big(0, \frac{1}{2}(Y_2 - C C^T)\big)$ gives $w = z + \xi_{\text{cl}}$ with $\mathbb{E}[e^{i \xi^T w}] = \chi_\rho(X_P^T \xi) e^{-\frac{1}{4}\xi^T Y_2 \xi}$. Finally, since $Y_1 \ge i\Omega_P$, there exists a zero-mean $k$-mode Gaussian state $\sigma_0$ with QCM $Y_1$; preparing the displaced state $D(w + c_P)\sigma_0 D(w + c_P)^\dagger$ produces output characteristic function
$$\mathbb{E}_w\!\big[e^{i \xi^T (w + c_P)} \chi_{\sigma_0}(\xi)\big] = \chi_\rho(X_P^T \xi)\, e^{i c_P^T \xi}\, e^{-\frac{1}{4}\xi^T (Y_1 + Y_2)\xi} = \chi_{\Phi(\rho)}(\xi).$$
Hence $\Phi$ is measure-and-prepare (entanglement-breaking) on all input states. $\square$

---

## 4. Theorem 1: Universal Bilateral Sandwich Factorization (All $k \ge 1, m \ge 0$, All $\gamma_\pm$)

**Theorem 1 (Universal Bilateral Sandwich Factorization and Exact EB Threshold).**  
*Under the hypotheses of Lemma 1, for every $k \ge 1$, $m \ge 0$, $\gamma_-, \gamma_+ \ge 0$ with $\sigma = \gamma_- + \gamma_+ > 0$, and $T > 0$:*
1. *(Pre-EB regime, $0 < T < T_{\text{EB}}$, where $g(T), h(T) \in (0, 1]$): There exist $k$-mode Gaussian unitary channels $\mathcal{U}_T, \mathcal{V}_T$ and a $k$-mode CPTP Gaussian channel $\mathcal{K}_T$ such that*
   $$\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T \tag{4.1}$$
   *as exact quantum channels acting on all (Gaussian or non-Gaussian) $k$-mode input states.*
2. *(EB regime, $T \ge T_{\text{EB}}$, where $g(T) = h(T) = 0$): The reduced channel $\Phi_T$ is entanglement-breaking (measure-and-prepare).*

**Proof.**

### Part 1: Pre-EB Regime ($0 < T < T_{\text{EB}}$)

Define three scalar weight functions on $[0, T]$:
$$w_B(\tau) := \gamma_- \int_0^\tau e^{-\delta s}\, ds = \begin{cases} \dfrac{\gamma_-}{\delta}(1 - e^{-\delta \tau}), & \delta \neq 0, \\[6pt] \kappa \tau, & \delta = 0, \end{cases}$$
$$w_A(\tau) := -\gamma_+ \int_0^{T - \tau} e^{\delta s}\, ds = \begin{cases} -\dfrac{\gamma_+}{\delta}(e^{\delta(T - \tau)} - 1), & \delta \neq 0, \\[6pt] -\kappa(T - \tau), & \delta = 0, \end{cases}$$
$$w_W(\tau) := h(T)\, e^{-\delta \tau}.$$
We verify five exact identities for all $\tau \in [0, T]$ (valid for $\delta > 0$, $\delta = 0$, and $\delta < 0$):
1. **Signs:** $w_B(\tau) \ge 0$, $-w_A(\tau) \ge 0$, and $w_W(\tau) > 0$.
2. **Differential equations:**
   $$\dot{w}_B + \delta w_B = \gamma_-, \qquad \dot{w}_A + \delta w_A = \gamma_+, \qquad \dot{w}_W + \delta w_W = 0.$$
   *(Verification for $\delta \neq 0$: $\dot{w}_B + \delta w_B = \gamma_- e^{-\delta\tau} + \gamma_-(1 - e^{-\delta\tau}) = \gamma_-$; $\dot{w}_A + \delta w_A = \gamma_+ e^{\delta(T-\tau)} - \gamma_+(e^{\delta(T-\tau)} - 1) = \gamma_+$; $\dot{w}_W + \delta w_W = 0$. The $\delta = 0$ case is immediate.)*
3. **Boundary values:**
   $$w_B(0) = 0, \qquad w_B(T) = \frac{\gamma_-}{\delta}(1 - e^{-\delta T}) = 1 - g(T),$$
   $$w_A(0) = -\frac{\gamma_+}{\delta}(e^{\delta T} - 1) = -(1 - h(T)), \qquad w_A(T) = 0,$$
   $$w_W(0) = h(T), \qquad w_W(T) = h(T) e^{-\delta T} = g(T).$$
   *(Check $1 - g(T)$ for $\delta \neq 0$: $1 - \frac{\gamma_- e^{-\delta T} - \gamma_+}{\delta} = \frac{(\gamma_- - \gamma_+) - \gamma_- e^{-\delta T} + \gamma_+}{\delta} = \frac{\gamma_-}{\delta}(1 - e^{-\delta T})$. Check $1 - h(T)$: $1 - \frac{\gamma_- - \gamma_+ e^{\delta T}}{\delta} = \frac{\gamma_+}{\delta}(e^{\delta T} - 1)$.)*
4. **Exact Partition of Unity:**
   $$w_B(\tau) + \big(-w_A(\tau)\big) + w_W(\tau) = 1 \qquad \forall\, \tau \in [0, T].$$
   *(Check: $F(\tau) := w_B - w_A + w_W$ satisfies $\dot{F} + \delta F = \gamma_- - \gamma_+ + 0 = \delta$ and $F(0) = 0 + (1 - h(T)) + h(T) = 1$, hence $F(\tau) \equiv 1$ uniquely!)*

Now define three real symmetric positive-semidefinite $2N \times 2N$ integral matrices:
$$M_B^*(T) := \int_0^T X(T, \tau) \Big[ w_B(\tau) D_{\text{net}}(\tau) + \gamma_- I_{2N} \Big] X(T, \tau)^T\, d\tau,$$
$$\widehat{M}_A^*(T) := \int_0^T X(T, \tau) \Big[ (-w_A(\tau)) D_{\text{net}}(\tau) + \gamma_+ I_{2N} \Big] X(T, \tau)^T\, d\tau,$$
$$W^*(T) := \int_0^T X(T, \tau) \Big[ w_W(\tau) D_{\text{net}}(\tau) \Big] X(T, \tau)^T\, d\tau.$$
By the partition of unity $w_B - w_A + w_W \equiv 1$ and $\gamma_- + \gamma_+ = \sigma$, their sum is **identically** $Y(T)$:
$$M_B^*(T) + \widehat{M}_A^*(T) + W^*(T) = \int_0^T X(T, \tau) \big(D_{\text{net}}(\tau) + \sigma I_{2N}\big) X(T, \tau)^T\, d\tau = Y(T). \tag{4.2}$$

Applying Lemma 2 (Eq. (3.1)) separately to $w_B$, $w_A$, and $w_W$ and subtracting from $M_B^*$, $\widehat{M}_A^*$, and $W^*$ yields three exact positive-semidefinite integral identities:
1. For $M_B^*(T)$ (using $w_B(T) = 1 - g(T)$, $w_B(0) = 0$, $\dot{w}_B + \delta w_B = \gamma_-$):
   $$M_B^*(T) - (1 - g(T)) i\Omega = \int_0^T X(T, \tau) \Big[ w_B(\tau)\, P_{\text{net}}(\tau) + \gamma_-(I_{2N} - i\Omega) \Big] X(T, \tau)^T\, d\tau \ge 0. \tag{4.3}$$
2. For $\widehat{M}_A^*(T)$ (using $w_A(T) = 0$, $-w_A(0) = 1 - h(T)$, $-w_A(\tau) \ge 0$, $\dot{w}_A + \delta w_A = \gamma_+$):
   $$\widehat{M}_A^*(T) - (1 - h(T)) X(T) i\Omega X(T)^T = \int_0^T X(T, \tau) \Big[ (-w_A(\tau))\, \overline{P_{\text{net}}(\tau)} + \gamma_+(I_{2N} - i\Omega) \Big] X(T, \tau)^T\, d\tau \ge 0. \tag{4.4}$$
3. For $W^*(T)$ (using $w_W(T) = g(T)$, $w_W(0) = h(T)$, $\dot{w}_W + \delta w_W = 0$):
   $$W^*(T) - i\big(g(T)\Omega - h(T) X(T)\Omega X(T)^T\big) = \int_0^T X(T, \tau) \Big[ w_W(\tau)\, P_{\text{net}}(\tau) \Big] X(T, \tau)^T\, d\tau \ge 0. \tag{4.5}$$

Now reduce (4.2)–(4.5) to the $k$ plant modes via $Y_P(T) = Y_{PP}(T) + X_{PC} V_C(0) X_{PC}^T$:
- **Output-side term:** If $g(T) < 1$, set $\Delta_B^* := M_B^*(T) / (1 - g(T)) \ge i\Omega$; its $PP$ principal block satisfies $\Delta_{B,P}^* := [\Delta_B^*]_{PP} \ge i\Omega_P$. (If $g(T) = 1$, which occurs only when $\gamma_- = 0$, set $\Delta_{B,P}^* := I_{2k}$ so that $(1 - g(T))\Delta_{B,P}^* = 0 = [M_B^*(T)]_{PP}$.)
- **Input-side term (with explicit PSD Schur-complement remainder):** Since $X(T)$ is invertible, if $h(T) < 1$ define $\Delta_A^* := (1 - h(T))^{-1} X(T)^{-1} \widehat{M}_A^*(T) X(T)^{-T}$; conjugating (4.4) by $X(T)^{-1}$ gives $\Delta_A^* \ge i\Omega$. Applying Lemma 3 (Eq. (3.2)) to $\Delta_A^*$ and $V_C(0)$ yields $\tilde{\Delta}_{A,P}^* \ge i\Omega_P$ and a real symmetric positive-semidefinite Schur-complement remainder $R_A^* := (1 - h(T)) R_{\text{Schur}} \ge 0$ such that
  $$[\widehat{M}_A^*(T)]_{PP} + (1 - h(T)) X_{PC} V_C(0) X_{PC}^T = (1 - h(T)) \begin{pmatrix} X_P & X_{PC} \end{pmatrix} \big(\Delta_A^* + (0_{2k} \oplus V_C(0))\big) \begin{pmatrix} X_P^T \\ X_{PC}^T \end{pmatrix} = (1 - h(T)) X_P \tilde{\Delta}_{A,P}^* X_P^T + R_A^*.$$
  (If $h(T) = 1$, which occurs only when $\gamma_+ = 0$, set $\tilde{\Delta}_{A,P}^* := I_{2k}$ and $R_A^* := 0$, so both sides vanish identically.)
- **Augmented middle term (retaining $R_A^* \ge 0$):** Taking the $PP$ principal block of (4.5), adding the remaining $h(T) X_{PC} V_C(0) X_{PC}^T$, and absorbing the real symmetric PSD remainder $R_A^* \ge 0$ gives the real symmetric matrix
  $$\widetilde{W}_P^* := W_P^* + R_A^* := [W^*(T)]_{PP} + h(T) X_{PC} V_C(0) X_{PC}^T + R_A^*.$$
  Because $R_A^* \ge 0$ and $V_C(0) - i\Omega_C \ge 0$, $\widetilde{W}_P^*$ obeys
  $$\widetilde{W}_P^* \ge W_P^* \ge i g(T)\Omega_P - i h(T) X_P \Omega_P X_P^T + h(T) X_{PC}\underbrace{\big(V_C(0) - i\Omega_C\big)}_{\ge \, 0} X_{PC}^T \ge i\big(g(T)\Omega_P - h(T) X_P \Omega_P X_P^T\big). \tag{4.6a}$$

Combining the three pieces via (4.2) gives the **exact** real symmetric $k$-mode plant-noise decomposition
$$Y_P(T) = (1 - g(T)) \Delta_{B,P}^* + (1 - h(T)) X_P \tilde{\Delta}_{A,P}^* X_P^T + \widetilde{W}_P^*, \tag{4.6b}$$
with $\Delta_{B,P}^* \ge i\Omega_P$, $\tilde{\Delta}_{A,P}^* \ge i\Omega_P$, and $\widetilde{W}_P^*$ real symmetric satisfying (4.6a). In particular, (4.6a)–(4.6b) immediately imply the master $k$-mode plant-noise inequality
$$Y_P(T) \ge (1 - g(T)) \Delta_{B,P}^* + (1 - h(T)) X_P \tilde{\Delta}_{A,P}^* X_P^T + i\big(g(T)\Omega_P - h(T) X_P \Omega_P X_P^T\big). \tag{4.6}$$

By Williamson's theorem, every real symmetric matrix $\Delta \ge i\Omega_P$ admits a symplectic diagonalization $\Delta = S D_\nu S^T$ with $S \in \mathrm{Sp}(2k, \mathbb{R})$ and $D_\nu = \operatorname{diag}(\nu_1, \nu_1, \dots, \nu_k, \nu_k)$, $\nu_j \ge 1$, hence $\Delta \ge S S^T$. Applying this to $\Delta_{B,P}^* \ge S_1 S_1^T$ (taking $S_1 = I_{2k}$ if $g(T) = 1$) and $\tilde{\Delta}_{A,P}^* \ge S_2 S_2^T$ (taking $S_2 = I_{2k}$ if $h(T) = 1$), we obtain $S_1, S_2 \in \mathrm{Sp}(2k, \mathbb{R})$ such that
$$Y_P(T) - (1 - g(T)) S_1 S_1^T - (1 - h(T)) X_P S_2 S_2^T X_P^T \ge i\big(g(T)\Omega_P - h(T) X_P \Omega_P X_P^T\big). \tag{4.7}$$

Now explicitly define the three channels in (4.1):
- $\mathcal{U}_T$: Gaussian unitary with symplectic matrix $S_1$ and output displacement $c_P(T)$: $(d, V) \mapsto (S_1 d + c_P(T), \; S_1 V S_1^T)$.
- $\mathcal{V}_T$: Gaussian unitary with symplectic matrix $S_2^{-1}$ and zero displacement: $(d, V) \mapsto (S_2^{-1} d, \; S_2^{-1} V S_2^{-T})$.
- $\mathcal{K}_T$: $k$-mode Gaussian map with zero displacement and
  $$X_{\mathcal{K}} := \sqrt{\frac{h(T)}{g(T)}}\, S_1^{-1} X_P S_2, \qquad Y_{\mathcal{K}} := \frac{1}{g(T)}\, S_1^{-1} \Big( Y_P(T) - (1 - g(T)) S_1 S_1^T - (1 - h(T)) X_P S_2 S_2^T X_P^T \Big) S_1^{-T}.$$

Check complete positivity of $\mathcal{K}_T$: using $S_1 \Omega_P S_1^T = S_2 \Omega_P S_2^T = \Omega_P$ and (4.7),
$$g(T) S_1 \big(Y_{\mathcal{K}} - i\Omega_P + i X_{\mathcal{K}} \Omega_P X_{\mathcal{K}}^T\big) S_1^T = Y_P(T) - (1 - g(T)) S_1 S_1^T - (1 - h(T)) X_P S_2 S_2^T X_P^T - i\big(g(T)\Omega_P - h(T) X_P \Omega_P X_P^T\big) \ge 0.$$
Since $g(T) > 0$ and $S_1$ is invertible, $Y_{\mathcal{K}} - i\Omega_P + i X_{\mathcal{K}}\Omega_P X_{\mathcal{K}}^T \ge 0$, so $\mathcal{K}_T$ is a valid CPTP $k$-mode Gaussian channel (requiring no invertibility of $X_P$).

Check exact composition of $\mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T$:
- Linear map: $S_1 \sqrt{g(T)} X_{\mathcal{K}} \sqrt{1/h(T)} S_2^{-1} = X_P$.
- Displacement: $c_P(T)$.
- Noise covariance:
  $$S_1 \Big[ g(T)\Big(X_{\mathcal{K}} \big(\tfrac{1}{h(T)} - 1\big) I_{2k} X_{\mathcal{K}}^T + Y_{\mathcal{K}}\Big) + (1 - g(T)) I_{2k} \Big] S_1^T = (1 - h(T)) X_P S_2 S_2^T X_P^T + g(T) S_1 Y_{\mathcal{K}} S_1^T + (1 - g(T)) S_1 S_1^T = Y_P(T).$$
Because a Gaussian channel is uniquely determined on all states (Gaussian and non-Gaussian) by $(X_P, Y_P, c_P)$, Eq. (4.1) holds identically.

### Part 2: Entanglement-Breaking Regime ($T \ge T_{\text{EB}}$)

When $T_{\text{EB}} < \infty$ and $T = T_{\text{EB}}$, we have $g(T_{\text{EB}}) = h(T_{\text{EB}}) = 0$ and $w_W(\tau) \equiv 0$, so $W^*(T_{\text{EB}}) = 0$ and (4.2)–(4.4) give the exact decomposition on all $N$ modes:
$$Y(T_{\text{EB}}) = M_B^*(T_{\text{EB}}) + \widehat{M}_A^*(T_{\text{EB}}), \qquad M_B^*(T_{\text{EB}}) \ge i\Omega, \qquad \widehat{M}_A^*(T_{\text{EB}}) \ge i X(T_{\text{EB}})\Omega X(T_{\text{EB}})^T.$$
For any $T > T_{\text{EB}}$, Markovian divisibility of the Lindblad evolution gives $\mathcal{E}_{0 \to T} = \mathcal{E}_{T_{\text{EB}} \to T} \circ \mathcal{E}_{0 \to T_{\text{EB}}}$; equivalently, setting
$$Y_1^{\text{full}}(T) := X(T, T_{\text{EB}}) M_B^*(T_{\text{EB}}) X(T, T_{\text{EB}})^T + Y(T, T_{\text{EB}}), \qquad Y_2^{\text{full}}(T) := X(T, T_{\text{EB}}) \widehat{M}_A^*(T_{\text{EB}}) X(T, T_{\text{EB}})^T,$$
we have $Y(T) = Y_1^{\text{full}}(T) + Y_2^{\text{full}}(T)$, $Y_1^{\text{full}}(T) \ge i\Omega$ (by CP of $\mathcal{E}_{T_{\text{EB}} \to T}$ and $M_B^*(T_{\text{EB}}) \ge i\Omega$), and $Y_2^{\text{full}}(T) \ge i X(T)\Omega X(T)^T$. Passing to the $k$ plant modes gives $Y_P(T) = Y_1 + Y_2$ with
$$Y_1 := [Y_1^{\text{full}}(T)]_{PP} \ge i\Omega_P, \qquad Y_2 := [Y_2^{\text{full}}(T)]_{PP} + X_{PC} V_C(0) X_{PC}^T \ge i X_P \Omega_P X_P^T + X_{PC}(V_C(0) + i\Omega_C) X_{PC}^T \ge i X_P \Omega_P X_P^T.$$
By Lemma 4, $\Phi_T$ is entanglement-breaking (measure-and-prepare) for all $T \ge T_{\text{EB}}$. $\square$

---

## 5. Corollary 1: Exact Full-Capacity No-Go for Pure Loss and Pure Amplification (All $k \ge 1$)

**Corollary 1 (Exact $k$-Mode Capacity No-Go under Pure Loss and Pure Amplification).**  
*For arbitrary $k \ge 1$ plant modes, $m \ge 0$ controller modes, and arbitrary (Gaussian or non-Gaussian) $k$-mode input states:*
1. **Pure loss** ($\gamma_- = \gamma > 0$, $\gamma_+ = 0$): *Here $T_{\text{EB}} = \infty$, $h(T) = 1$ ($\mathcal{B}_1 = \mathrm{id}$), and $g(T) = e^{-\gamma T}$. Setting $\mathcal{N}_T := \mathcal{K}_T \circ \mathcal{V}_T$, Theorem 1 specializes to the exact one-sided factorization*
   $$\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{e^{-\gamma T}}^{\otimes k} \circ \mathcal{N}_T = \mathcal{U}_T \circ \mathcal{E}_{\text{direct}, T}^{\otimes k} \circ \mathcal{N}_T. \tag{5.1}$$
   *By the data-processing inequality for any operational capacity $\mathcal{C} \in \{Q, Q_2, P, P_2\}$ (unassisted quantum capacity $Q$, two-way LOCC-assisted quantum capacity $Q_2$, private capacity $P$, two-way secret-key capacity $P_2$),*
   $$\mathcal{C}(\Phi_T) \le \mathcal{C}\!\big(\mathcal{A}_{e^{-\gamma T}}^{\otimes k}\big). \tag{5.2}$$
   *In particular, $Q(\Phi_T) \le k \max\!\left(0, \log_2 \frac{e^{-\gamma T}}{1 - e^{-\gamma T}}\right)$ (matching the pure-loss formula cited in [AS26]), so $Q(\Phi_T) = 0$ for all $T \ge \frac{\ln 2}{\gamma}$.*
2. **Pure quantum amplifier** ($\gamma_- = 0$, $\gamma_+ = \gamma > 0$): *Here $T_{\text{EB}} = \infty$, $g(T) = 1$ ($\mathcal{A}_1 = \mathrm{id}$), and $h(T) = e^{-\gamma T}$. Setting $\mathcal{M}_T := \mathcal{U}_T \circ \mathcal{K}_T$, Theorem 1 specializes to*
   $$\Phi_T = \mathcal{M}_T \circ \mathcal{B}_{e^{\gamma T}}^{\otimes k} \circ \mathcal{V}_T = \mathcal{M}_T \circ \mathcal{E}_{\text{direct}, T}^{\otimes k} \circ \mathcal{V}_T, \tag{5.3}$$
   *and hence $\mathcal{C}(\Phi_T) \le \mathcal{C}\!\big(\mathcal{B}_{e^{\gamma T}}^{\otimes k}\big)$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$.*

**Proof.** Immediate from Theorem 1 and data processing under pre-/post-composition with CPTP channels. $\square$

---

## 6. Theorem 2: Exact Niset–Fiurášek–Cerf Degradation, Multimode Logarithmic Negativity, Holevo–Werner $Q_\Theta$ Bound, and Exact Cutoffs (All $k \ge 1$, All $\gamma_\pm$)

**Theorem 2 (Universal PPT / Entanglement-Degradation / Transpose-Capacity No-Go).**  
*Under the hypotheses of Lemma 1, for every $k \ge 1$, $m \ge 0$, $\gamma_-, \gamma_+ \ge 0$ with $\sigma > 0$, and $T > 0$:*
1. *(Universal PPT Matrix Inequality):*
   $$Y_P(T) \ge i\, p_{\text{direct}}(T)\, \big(\Omega_P + X_P(T)\Omega_P X_P(T)^T\big). \tag{6.1}$$
2. *(Single-Mode Niset–Fiurášek–Cerf Entanglement Degradation, $k = 1$):*
   $$D[\Phi_T] := \min\!\left\{\frac{\det Y_P(T)}{(1 + \det X_P(T))^2},\, 1\right\} \ge p_{\text{direct}}(T)^2 = D[\mathcal{E}_{\text{direct}, T}]. \tag{6.2}$$
3. *(Multimode Gaussian PPT Symplectic Spectrum & Logarithmic Negativity, all $k \ge 1$): For every bipartite Gaussian state $\rho_{RP}$ on $k_R + k$ modes (arbitrary $k_R \ge 1$), the partial-transpose QCM $V_{\text{out}}^{T_P}$ of $(\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})$ satisfies $V_{\text{out}}^{T_P} \ge i\, p_{\text{direct}}(T)(\Omega_R \oplus \Omega_P)$, has at most $k$ symplectic eigenvalues $< 1$, and obeys*
   $$E_N\big((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})\big) \le k \max\!\big(0, -\log_2 p_{\text{direct}}(T)\big) = E_N^{\max}\big(\mathcal{E}_{\text{direct}, T}^{\otimes k}\big). \tag{6.3}$$
4. *(Universal Holevo–Werner Transpose-Norm Bound for Arbitrary Non-Gaussian Inputs, all $k \ge 1$): With $Q_\Theta(\Phi) := \log_2 \|\Phi \circ \Theta\|_\diamond = \log_2 \|\Theta \circ \Phi\|_\diamond = \log_2 \|\Phi^* \circ \Theta\|_{\text{cb}}$,*
   $$Q(\Phi_T) \le Q_\varepsilon(\Phi_T) \le Q_\Theta(\Phi_T) \le -k \log_2 p_{\text{direct}}(T) = Q_\Theta\big(\mathcal{E}_{\text{direct}, T}^{\otimes k}\big), \tag{6.4}$$
   *and for every (Gaussian or non-Gaussian) bipartite state $\rho_{RP}$,*
   $$E_N\big((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})\big) := \log_2 \big\|\big((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})\big)^{T_P}\big\|_1 \le -k \log_2 p_{\text{direct}}(T) = E_N^{\max}\big(\mathcal{E}_{\text{direct}, T}^{\otimes k}\big). \tag{6.5}$$
5. *(Pre-Threshold Factor-Based Bound and Exact Zero-Capacity / EB Thresholds, all $k \ge 1$):*
   - *In the pre-threshold regime $0 < T < T_{\text{EB}}$ (where $g(T), h(T) \in (0, 1]$),*
     $$Q(\Phi_T) \le \min\!\Big\{ Q\!\big(\mathcal{A}_{g(T)}^{\otimes k}\big),\; Q\!\big(\mathcal{B}_{1/h(T)}^{\otimes k}\big),\; Q_\Theta\!\big(\mathcal{E}_{\text{direct}, T}^{\otimes k}\big) \Big\}, \tag{6.6}$$
     *and in particular $Q(\Phi_T) = 0$ whenever $0 < g(T) \le 1/2$ (matching the exact antidegradability cutoff of $\mathcal{E}_{\text{direct}, T}$).*
   - *In the threshold and post-threshold regime $T \ge T_{\text{EB}}$ (where $g(T) = h(T) = 0$ and $p_{\text{direct}}(T) = 1$), $\Phi_T$ is entanglement-breaking (Theorem 1, Part 2) and $Q_\Theta(\Phi_T) = 0$, hence $\mathcal{C}(\Phi_T) = 0$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$ (in particular $Q(\Phi_T) = 0$).*

**Proof.**

*Proof of (1):* For $T \ge T_{\text{EB}}$ ($p_{\text{direct}}(T) = 1$), Part 2 of Theorem 1 gives $Y_P = Y_1 + Y_2$ with $Y_1 \ge i\Omega_P$ and $Y_2 \ge i X_P\Omega_P X_P^T$, so summing yields $Y_P \ge i(\Omega_P + X_P\Omega_P X_P^T)$. For $0 < T < T_{\text{EB}}$, Eq. (4.6b) gives the exact decomposition
$$Y_P(T) = (1 - g)\Delta_{B,P}^* + (1 - h) X_P \tilde{\Delta}_{A,P}^* X_P^T + \widetilde{W}_P^*,$$
where $\Delta_{B,P}^* \ge i\Omega_P$, $\tilde{\Delta}_{A,P}^* \ge i\Omega_P$, and $\widetilde{W}_P^* = W_P^* + R_A^*$ (retaining the PSD Schur-complement remainder $R_A^* \ge 0$) is real symmetric and satisfies $\widetilde{W}_P^* \ge i(g\Omega_P - h X_P\Omega_P X_P^T)$ by Eq. (4.6a). Because $\widetilde{W}_P^*$ is real symmetric, entrywise complex conjugation also gives $\widetilde{W}_P^* \ge i(-g\Omega_P + h X_P\Omega_P X_P^T)$. Taking the convex combination with weight $\alpha := \frac{g}{g + h} \in (0, 1)$ on the first inequality and $1 - \alpha = \frac{h}{g + h}$ on the second gives
$$\widetilde{W}_P^* \ge i\big((2\alpha - 1) g \Omega_P - (2\alpha - 1) h X_P\Omega_P X_P^T\big).$$
Adding $(1 - g)\Delta_{B,P}^* \ge (1 - g) i\Omega_P$ and $(1 - h) X_P \tilde{\Delta}_{A,P}^* X_P^T \ge (1 - h) i X_P\Omega_P X_P^T$ (both holding trivially even at the boundary $g = 1$ or $h = 1$) yields
$$Y_P(T) \ge i\big(1 - 2(1-\alpha)g\big)\Omega_P + i\big(1 - 2\alpha h\big) X_P\Omega_P X_P^T = i\left(1 - \frac{2 g h}{g + h}\right)\big(\Omega_P + X_P\Omega_P X_P^T\big).$$
By Scalar Identity 4 in Section 1.2, $1 - \frac{2gh}{g+h} = p_{\text{direct}}(T)$, proving (6.1). (Alternatively, (6.1) follows directly in one line from Lemma 2 with the single weight $w(\tau)$ solving $\dot{w} + \delta w = \sigma$ from $w(0) = -p_{\text{direct}}(T)$ to $w(T) = +p_{\text{direct}}(T)$ for $T \le T_{\text{EB}}$, clamped at $w(\tau) \equiv 1$ on $[T_{\text{EB}}, T]$.)

*Proof of (2):* For $k = 1$, $X_P \Omega_1 X_P^T = (\det X_P)\Omega_1$, so (6.1) becomes $Y_P \ge i\, p_{\text{direct}}(T)(1 + \det X_P)\Omega_1$. For any $2 \times 2$ real symmetric $Y_P \ge 0$ and $\alpha \in \mathbb{R}$, $Y_P \ge i\alpha \Omega_1 \iff \det Y_P \ge \alpha^2$. Thus $\det Y_P \ge p_{\text{direct}}(T)^2(1 + \det X_P)^2$. If $1 + \det X_P = 0$, CP gives $\det Y_P \ge (\det X_P - 1)^2 = 4 > 0$ so $D[\Phi_T] = 1 \ge p_{\text{direct}}(T)^2$; otherwise dividing by $(1 + \det X_P)^2 > 0$ yields (6.2).

*Proof of (3):* Write $p := p_{\text{direct}}(T) \in (0, 1]$ and let $V_{\text{in}} = \begin{pmatrix} A & B \\ B^T & C \end{pmatrix} \ge i(\Omega_R \oplus \Omega_P)$ be the QCM of $\rho_{RP}$. Since $V_{\text{in}} \ge 0$ and $p \le 1$, we have $V_{\text{in}} \ge p V_{\text{in}} \ge i p (\Omega_R \oplus \Omega_P)$. Letting $\Theta_P = \operatorname{diag}(1, -1, \dots, 1, -1)$ be the momentum-reversal matrix on $P$ ($\Theta_P \Omega_P \Theta_P = -\Omega_P$), we have $V_{\text{out}}^{T_P} = (I_R \oplus \Theta_P) V_{\text{out}} (I_R \oplus \Theta_P)$, so $V_{\text{out}}^{T_P} \ge i p(\Omega_R \oplus \Omega_P)$ is equivalent to $V_{\text{out}} \ge i p(\Omega_R \oplus (-\Omega_P))$. Compute directly:
$$V_{\text{out}} - i p(\Omega_R \oplus (-\Omega_P)) = \begin{pmatrix} I_R & 0 \\ 0 & X_P \end{pmatrix}\big(V_{\text{in}} - i p(\Omega_R \oplus \Omega_P)\big)\begin{pmatrix} I_R & 0 \\ 0 & X_P^T \end{pmatrix} + \begin{pmatrix} 0 & 0 \\ 0 & Y_P + i p(\Omega_P + X_P\Omega_P X_P^T) \end{pmatrix} \ge 0,$$
where the second term is PSD by complex conjugation of (6.1). Therefore every symplectic eigenvalue $\nu_j$ of $V_{\text{out}}^{T_P}$ satisfies $\nu_j \ge p$. Moreover,
$$V_{\text{out}} - i(\Omega_R \oplus (-\Omega_P)) = \underbrace{\big(V_{\text{out}} - i(\Omega_R \oplus \Omega_P)\big)}_{\ge \, 0} + \big(0_R \oplus 2 i \Omega_P\big).$$
Because $2 i\Omega_P$ has exactly $k$ negative eigenvalues (equal to $-2$) and $k$ positive eigenvalues, Weyl's inertia monotonicity implies that $V_{\text{out}} - i(\Omega_R \oplus (-\Omega_P))$, and hence $V_{\text{out}}^{T_P} - i(\Omega_R \oplus \Omega_P)$, has at most $k$ negative eigenvalues. By Williamson's theorem on $V_{\text{out}}^{T_P} = S D_\nu S^T$, the number of symplectic eigenvalues $\nu_j < 1$ equals the number of negative eigenvalues of $V_{\text{out}}^{T_P} - i(\Omega_R \oplus \Omega_P)$, so at most $k$ symplectic eigenvalues satisfy $\nu_j < 1$. Therefore
$$E_N\big((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})\big) = -\sum_{\nu_j < 1} \log_2 \nu_j \le k \max(0, -\log_2 p) = E_N^{\max}\big(\mathcal{E}_{\text{direct}, T}^{\otimes k}\big),$$
where the equality $E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = -k \log_2 p$ (approached strictly from below as $r \to \infty$ by $k$ two-mode squeezed vacuum probes for $0 < T < T_{\text{EB}}$, and attained with $E_N = 0$ for $T \ge T_{\text{EB}}$) is proved directly in Part (4) below.

*Proof of (4):* First note the general norm identity for any quantum channel $\Phi$: since the full transpose $\Theta_R \otimes \Theta_P$ is an isometric involution on trace-class operators ($\|X^T\|_1 = \|X\|_1$) and satisfies $(\Theta_R \otimes \Theta_P) \circ (\mathrm{id}_R \otimes (\Theta_P \circ \Phi)) \circ (\Theta_R \otimes \Theta_P) = \mathrm{id}_R \otimes (\Phi \circ \Theta_P)$, we have identically $\|\Phi \circ \Theta\|_\diamond = \|\Theta \circ \Phi\|_\diamond = \|\Phi^* \circ \Theta\|_{\text{cb}} = \|\Theta \circ \Phi^*\|_{\text{cb}}$ (which is the norm denoted $\|\Phi \Theta\|_{\text{cb}}$ in [HW01, Section II.B]).

Recall from Lemma 1 that $Y_P(T) > 0$ strictly for all $T > 0$, and let $K := \Omega_P + X_P(T)\Omega_P X_P(T)^T$. Since $K$ is $2k \times 2k$ real skew-symmetric, $Y_P^{-1/2} K Y_P^{-1/2}$ is real skew-symmetric and admits an orthogonal Schur decomposition into $s \le k$ nonzero $2 \times 2$ blocks $\mu_\ell \Omega_1$ ($\mu_\ell > 0$) plus a $(2k - 2s)$-dimensional zero block. That is, there exists an invertible $L = Y_P^{1/2} O$ ($O \in O(2k)$) such that
$$Y_P = L I_{2k} L^T, \qquad K = L \left(\bigoplus_{\ell=1}^s \mu_\ell \Omega_1 \oplus 0_{2k - 2s}\right) L^T.$$
Inequality (6.1) is equivalent to $I_{2k} \ge i p_{\text{direct}}(T) Y_P^{-1/2} K Y_P^{-1/2}$, which holds if and only if $\mu_\ell \le p_{\text{direct}}(T)^{-1}$ for every $\ell = 1, \dots, s$.

Now apply the Holevo–Werner twisted-positivity norm upper bound [HW01, Section IV.D, Eqs. (4.42)–(4.46)] to the composed linear bosonic map $\Phi_T \circ \Theta$ (whose twisted symplectic form is $\Delta'' = \Omega_P - X_P(-\Omega_P)X_P^T = K$ and Gaussian damping factor is $f(\xi) = e^{-\frac{1}{4}\xi^T Y_P \xi}$). Under the change of coordinates $u = L^T \xi$, the twisted positivity kernel
$$M_{rs} = e^{-\frac{1}{4}(\xi_r - \xi_s)^T Y_P (\xi_r - \xi_s)} \exp\!\Big(-\frac{i}{2}\xi_r^T K \xi_s\Big)$$
factors into the product of $s$ one-mode Gaussian kernels with Holevo–Werner parameter $2\gamma_\ell = 1/\mu_\ell$ (each contributing trace norm $\max(1, \frac{1}{2\gamma_\ell}) = \max(1, \mu_\ell)$ by [HW01, Eq. (4.46)]) and a classical positive-definite Gaussian kernel on $\mathbb{R}^{2k - 2s}$ (which is already positive definite and contributes factor $1$). Decomposing each one-mode Hermitian trace-class operator $\rho_{\gamma_\ell} = \rho_{\gamma_\ell}^+ - \rho_{\gamma_\ell}^-$ into positive and negative parts and taking products decomposes $\Phi_T \circ \Theta = \Phi_+ - \Phi_-$ into CP maps with $\Phi_+(I) + \Phi_-(I) = \prod_{\ell=1}^s \max(1, \mu_\ell)$. Hence
$$\|\Phi_T \circ \Theta\|_\diamond = \|\Theta \circ \Phi_T\|_\diamond = \|\Phi_T^* \circ \Theta\|_{\text{cb}} \le \prod_{\ell=1}^s \max(1, \mu_\ell) \le \big(p_{\text{direct}}(T)^{-1}\big)^s \le p_{\text{direct}}(T)^{-k}.$$
Taking $\log_2$ and applying Holevo–Werner [HW01, Eq. (2.9)] yields $Q(\Phi_T) \le Q_\varepsilon(\Phi_T) \le Q_\Theta(\Phi_T) \le -k \log_2 p_{\text{direct}}(T)$, and for every (Gaussian or non-Gaussian) bipartite state $\rho_{RP}$,
$$\big\|\big((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})\big)^{T_P}\big\|_1 = \big\|(\mathrm{id}_R \otimes (\Theta \circ \Phi_T))(\rho_{RP})\big\|_1 \le \|\Theta \circ \Phi_T\|_\diamond \le p_{\text{direct}}(T)^{-k},$$
giving $E_N((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})) \le -k \log_2 p_{\text{direct}}(T)$.

To establish the **exact direct-channel equalities** $Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = -k \log_2 p_{\text{direct}}(T)$ (note that [HW01, Eq. (5.53)] proves only the upper bound $\le$), we prove the matching lower bound using the squeezed-probe limit. For $k = 1$ and squeezing parameter $r \ge 0$, let $\psi_r = |\psi_r\rangle\langle\psi_r|$ be the two-mode squeezed vacuum (TMSV) state on $R \otimes P$ with QCM
$$V_{\text{in}}(r) = \begin{pmatrix} c I_2 & s Z \\ s Z & c I_2 \end{pmatrix}, \qquad c := \cosh(2r),\quad s := \sinh(2r),\quad Z := \operatorname{diag}(1, -1).$$
Applying $\mathrm{id}_R \otimes \mathcal{E}_{\text{direct}, T}$ (with $X_{\text{dir}} = \sqrt{\eta_0}\, I_2$, $Y_{\text{dir}} = y_0 I_2$) and taking the partial transpose on $P$ yields the Hermitian trace-class Gaussian operator $\sigma_r^{T_P} := \big((\mathrm{id}_R \otimes \mathcal{E}_{\text{direct}, T})(\psi_r)\big)^{T_P}$ with characteristic function $\exp(-\frac{1}{4}\xi^T V_{\text{out}}^{T_P}(r) \xi)$, where
$$V_{\text{out}}^{T_P}(r) = (I_2 \oplus Z) V_{\text{out}}(r) (I_2 \oplus Z) = M(r) \otimes I_2, \qquad M(r) := \begin{pmatrix} c & \sqrt{\eta_0}\, s \\ \sqrt{\eta_0}\, s & \eta_0 c + y_0 \end{pmatrix} > 0.$$
Diagonalize $M(r) = O \operatorname{diag}(\lambda_-(r), \lambda_+(r)) O^T$ with $O \in O(2)$ and $0 < \lambda_-(r) \le \lambda_+(r)$. Then $S := O^T \otimes I_2$ is orthogonal and symplectic ($S(\Omega_1 \oplus \Omega_1)S^T = (O^T O)\otimes \Omega_1 = \Omega_1 \oplus \Omega_1$), so its Gaussian unitary $U_S$ transforms $\sigma_r^{T_P}$ to an operator with characteristic function $\exp(-\frac{\lambda_-(r)}{4}(\xi_1^2 + \xi_2^2))\exp(-\frac{\lambda_+(r)}{4}(\xi_3^2 + \xi_4^2))$. For every $\nu > 0$, the single-mode Hermitian trace-class operator $\rho_{\text{th}}(\nu) := \frac{2}{\nu + 1}\sum_{n=0}^\infty \left(\frac{\nu - 1}{\nu + 1}\right)^n |n\rangle\langle n|$ converges absolutely in trace norm (since $|\frac{\nu - 1}{\nu + 1}| < 1$), has characteristic function $\operatorname{Tr}(\rho_{\text{th}}(\nu) e^{i(\xi_1 q + \xi_2 p)}) = \frac{2}{\nu+1} e^{-\|\xi\|^2/4} \sum_{n=0}^\infty \left(\frac{\nu-1}{\nu+1}\right)^n L_n(\|\xi\|^2/2) = e^{-\frac{\nu}{4}\|\xi\|^2}$ (cf. [HW01, Eqs. (3.24)–(3.25)]), and has exact trace norm $\|\rho_{\text{th}}(\nu)\|_1 = \max(1, \nu^{-1})$ ([HW01, Eq. (4.46)] with $\gamma = \nu/2$). By uniqueness of the quantum Fourier–Weyl transform, $U_S \sigma_r^{T_P} U_S^\dagger = \rho_{\text{th}}(\lambda_-(r)) \otimes \rho_{\text{th}}(\lambda_+(r))$, so $\|\sigma_r^{T_P}\|_1 = \max(1, \lambda_-(r)^{-1})\max(1, \lambda_+(r)^{-1})$. Moreover, complete positivity of $\mathcal{E}_{\text{direct}, T}$ gives $y_0 \ge |1 - \eta_0|$ and hence $\operatorname{tr} M(r) = (1 + \eta_0) c + y_0 \ge 1 + \eta_0 + |1 - \eta_0| \ge 2$, which forces $\lambda_+(r) \ge \frac{1}{2}\operatorname{tr} M(r) \ge 1$ for every $r \ge 0$. Thus
$$\|\sigma_r^{T_P}\|_1 = \max\!\big(1, \lambda_-(r)^{-1}\big), \qquad E_N(\sigma_r) = \max\!\big(0, -\log_2 \lambda_-(r)\big) \qquad \forall\, r \ge 0.$$
Using $c^2 - s^2 = 1$, we have $\det M(r) = c(\eta_0 c + y_0) - \eta_0 s^2 = \eta_0 + y_0 c$, and therefore
$$\lambda_-(r) = \frac{\det M(r)}{\lambda_+(r)} = \frac{\eta_0 + y_0 c}{\frac{1}{2}\big((1 + \eta_0)c + y_0\big) + \frac{1}{2}\sqrt{\big((1 + \eta_0)c + y_0\big)^2 - 4(\eta_0 + y_0 c)}} \xrightarrow{r \to \infty} \frac{y_0}{1 + \eta_0}.$$
Taking $k$ independent copies $\psi_r^{\otimes k}$ gives, for every $T > 0$,
$$\|\Theta \circ \mathcal{E}_{\text{direct}, T}^{\otimes k}\|_\diamond \ge \sup_{r \ge 0} \big\|\big((\mathrm{id}_{R^k} \otimes \mathcal{E}_{\text{direct}, T}^{\otimes k})(\psi_r^{\otimes k})\big)^{T_P}\big\|_1 \ge \lim_{r \to \infty} \big(\max\!\big(1, \lambda_-(r)^{-1}\big)\big)^k = \left(\max\!\left(1, \frac{1 + \eta_0}{y_0}\right)\right)^k = p_{\text{direct}}(T)^{-k}.$$
Combining this with the upper bound $\|\Theta \circ \mathcal{E}_{\text{direct}, T}^{\otimes k}\|_\diamond \le p_{\text{direct}}(T)^{-k}$ proves exact equality $\|\mathcal{E}_{\text{direct}, T}^{\otimes k} \circ \Theta\|_\diamond = \|\Theta \circ \mathcal{E}_{\text{direct}, T}^{\otimes k}\|_\diamond = p_{\text{direct}}(T)^{-k}$, and taking $\log_2$ proves both (6.4) and (6.5) with $Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = -k \log_2 p_{\text{direct}}(T)$. (Note also that for $0 < T < T_{\text{EB}}$, evaluating the characteristic polynomial $P(\lambda) = \lambda^2 - ((1+\eta_0)c + y_0)\lambda + (\eta_0 + y_0 c)$ at $\lambda = p_{\text{direct}}(T) = \frac{y_0}{1+\eta_0} < 1$ gives $P(p_{\text{direct}}(T)) = \eta_0(1 - p_{\text{direct}}(T)^2) > 0$ while $\frac{1}{2}\operatorname{tr} M(r) \ge 1 > p_{\text{direct}}(T)$, so $\lambda_-(r) > p_{\text{direct}}(T)$ strictly for every finite $r \ge 0$ and $E_N(\sigma_r^{\otimes k})$ approaches $-k\log_2 p_{\text{direct}}(T)$ strictly from below as $r \to \infty$; for $T \ge T_{\text{EB}}$, $E_N = 0$ is attained on every state.)

*Proof of (5):* In the pre-threshold regime $0 < T < T_{\text{EB}}$, $g(T), h(T) \in (0, 1]$, so both $\mathcal{A}_{g(T)}^{\otimes k}$ and $\mathcal{B}_{1/h(T)}^{\otimes k}$ are well-defined CPTP Gaussian channels and Theorem 1, Part 1 (Eq. (4.1)) applies. Grouping factors in Eq. (4.1) gives both $\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ (\mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T)$ and $\Phi_T = (\mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T) \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T$. Data processing together with (6.4) yields (6.6). Whenever $0 < g(T) \le 1/2$, $\mathcal{A}_{g(T)}$ is antidegradable (2-extendable), so $Q(\mathcal{A}_{g(T)}^{\otimes k}) = 0$ and thus $Q(\Phi_T) = 0$. In the threshold and post-threshold regime $T \ge T_{\text{EB}}$ ($g(T) = h(T) = 0$, $p_{\text{direct}}(T) = 1$), $\Phi_T$ is entanglement-breaking by Theorem 1, Part 2 (and $Q_\Theta(\Phi_T) \le -k \log_2(1) = 0$ by (6.4)), so $\mathcal{C}(\Phi_T) = 0$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$. $\square$

---

## 7. Theorem 3: Exact Single-Mode Direct-Channel Factorization for All Thermal and Additive Noise ($k = 1$, All $m \ge 0$, All $\gamma_\pm$)

**Theorem 3 (Exact Single-Mode Direct-Channel Factorization and Full-Capacity No-Go).**  
*Let $k = 1$, $m \ge 0$ be arbitrary, and let $\gamma_-, \gamma_+ \ge 0$ satisfy $\sigma = \gamma_- + \gamma_+ > 0$ (covering pure loss, arbitrary thermal loss $\bar{n} > 0$, classical additive Gaussian noise, and pure or thermal amplification). For every $T > 0$, set $\tau := \det X_P(T) \in \mathbb{R}$, $\eta_0 := e^{-\delta T} > 0$, and $y_0 := \sqrt{\det Y_{\text{dir}}(T)}$:*
1. *If $T \ge T_{\text{EB}}$ or $\tau \le 0$, then $\Phi_T$ is entanglement-breaking.*
2. *If $0 < T < T_{\text{EB}}$ and $\tau \ge \eta_0$, there exist a 1-mode Gaussian unitary $\mathcal{U}_T$ and a 1-mode CPTP Gaussian channel $\mathcal{N}_T$ such that*
   $$\Phi_T = \mathcal{U}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{N}_T. \tag{7.1}$$
3. *If $0 < T < T_{\text{EB}}$ and $0 < \tau \le \eta_0$, there exist a 1-mode Gaussian unitary $\mathcal{V}_T$ and a 1-mode CPTP Gaussian channel $\mathcal{M}_T$ such that*
   $$\Phi_T = \mathcal{M}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{V}_T. \tag{7.2}$$

*Consequently, for $k = 1$ and every $(\gamma_-, \gamma_+)$ and $T > 0$, every operational capacity $\mathcal{C} \in \{Q, Q_2, P, P_2\}$ (over arbitrary Gaussian or non-Gaussian inputs) obeys*
$$\mathcal{C}(\Phi_T) \le \mathcal{C}(\mathcal{E}_{\text{direct}, T}). \tag{7.3}$$

**Proof.**

*Case 1 ($T \ge T_{\text{EB}}$ or $\tau \le 0$):* If $T \ge T_{\text{EB}}$, $\Phi_T$ is entanglement-breaking by Theorem 1, Part 2. If $\tau = \det X_P \le 0$, then $Y_P \ge i(1 - \tau)\Omega_1$ (CP of $\Phi_T$) has $1 - \tau = 1 + |\tau| \ge 1$. Write $Y_P = y S_0 S_0^T$ where $y := \sqrt{\det Y_P} \ge 1 + |\tau|$ and $S_0 := y^{-1/2} Y_P^{1/2} \in \mathrm{Sp}(2, \mathbb{R})$. Splitting $Y_P = Y_1 + Y_2$ with $Y_1 := S_0 S_0^T \ge i\Omega_1$ and $Y_2 := (y - 1) S_0 S_0^T \ge |\tau| S_0 S_0^T \ge i |\tau| \Omega_1 = -i X_P \Omega_1 X_P^T$ (hence $Y_2 \ge i X_P \Omega_1 X_P^T$ by conjugation) proves $\Phi_T$ is entanglement-breaking by Lemma 4 (cf. [NFC09, p. 3]). Hence $\mathcal{C}(\Phi_T) = 0 \le \mathcal{C}(\mathcal{E}_{\text{direct}, T})$.

Now assume $0 < T < T_{\text{EB}}$ (so $g := g(T) \in (0, 1]$, $h := h(T) \in (0, 1]$, $g = \eta_0 h \le \eta_0$, $y_0 = 1 + \eta_0 - 2g$) and $\tau > 0$. Recall the elementary $2 \times 2$ Minkowski determinant inequality: for any $2 \times 2$ real symmetric PSD matrices $A, B \ge 0$, $\sqrt{\det(A + B)} \ge \sqrt{\det A} + \sqrt{\det B}$ (for $A > 0$, $\det(A+B)/\det A = (1+\lambda_1)(1+\lambda_2) \ge (1 + \sqrt{\lambda_1\lambda_2})^2$ by AM-GM; the boundary follows by continuity). By induction, for three $2 \times 2$ PSD matrices $A, B, C \ge 0$, $\sqrt{\det(A+B+C)} \ge \sqrt{\det A} + \sqrt{\det B} + \sqrt{\det C}$.

From the exact decomposition Eq. (4.6b) for $k = 1$, we have $Y_P(T) = A + B + C$ with
- $A := (1 - g)\Delta_{B,P}^* \ge 0$, $\sqrt{\det A} \ge 1 - g$ (since $\Delta_{B,P}^* \ge i\Omega_1 \implies \det \Delta_{B,P}^* \ge 1$, and $A = 0$ with $1 - g = 0$ if $g = 1$);
- $B := (1 - h) X_P \tilde{\Delta}_{A,P}^* X_P^T \ge 0$, $\sqrt{\det B} = (1 - h)\tau \sqrt{\det \tilde{\Delta}_{A,P}^*} \ge (1 - h)\tau$ (with $B = 0$ and $1 - h = 0$ if $h = 1$);
- $C := \widetilde{W}_P^* = W_P^* + R_A^*$ (real symmetric, retaining the PSD Schur-complement remainder $R_A^* \ge 0$), which satisfies $C \ge i(g - h\tau)\Omega_1$ by Eq. (4.6a), hence $C \ge -i(g - h\tau)\Omega_1$ by entrywise complex conjugation, so $C \ge 0$ (by averaging) and $\det C \ge (g - h\tau)^2$, i.e., $\sqrt{\det C} \ge |g - h\tau|$.

Therefore $y := \sqrt{\det Y_P}$ satisfies the universal lower bound
$$y \ge (1 - g) + (1 - h)\tau + |g - h\tau|. \tag{7.4}$$
Let $S_0 := y^{-1/2} Y_P^{1/2} \in \mathrm{Sp}(2, \mathbb{R})$, so that $Y_P = y\, S_0 S_0^T$.

*Case 2 ($\tau \ge \eta_0$):* Since $h \tau \ge h \eta_0 = g$, we have $|g - h\tau| = h\tau - g$, and (7.4) simplifies to
$$y \ge (1 - g) + (1 - h)\tau + (h\tau - g) = 1 + \tau - 2g = (1 + \eta_0 - 2g) + (\tau - \eta_0) = y_0 + (\tau - \eta_0). \tag{7.5}$$
Set $\mathcal{U}_T$ to be the 1-mode Gaussian unitary $(S_0, c_P(T))$ and define $\mathcal{N}_T$ with $c_{\mathcal{N}} = 0$ and
$$X_{\mathcal{N}} := \eta_0^{-1/2} S_0^{-1} X_P, \qquad Y_{\mathcal{N}} := \eta_0^{-1} S_0^{-1}(Y_P - y_0 S_0 S_0^T) S_0^{-T} = \frac{y - y_0}{\eta_0} I_2.$$
Composition $\mathcal{U}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{N}_T$ reproduces $(X_P, Y_P, c_P)$ identically. Moreover, $\det X_{\mathcal{N}} = \tau / \eta_0 \ge 1$, and by (7.5),
$$Y_{\mathcal{N}} = \frac{y - y_0}{\eta_0} I_2 \ge \frac{\tau - \eta_0}{\eta_0} I_2 = (\det X_{\mathcal{N}} - 1) I_2 \ge i(1 - \det X_{\mathcal{N}})\Omega_1,$$
so $\mathcal{N}_T$ is CPTP, proving (7.1).

*Case 3 ($0 < \tau \le \eta_0$):* Since $h \tau \le h \eta_0 = g$, we have $|g - h\tau| = g - h\tau$, and (7.4) simplifies to
$$y \ge (1 - g) + (1 - h)\tau + (g - h\tau) = 1 + (1 - 2h)\tau = \frac{\tau}{\eta_0}(1 + \eta_0 - 2\eta_0 h) + \left(1 - \frac{\tau}{\eta_0}\right) = \frac{\tau}{\eta_0} y_0 + \left(1 - \frac{\tau}{\eta_0}\right). \tag{7.6}$$
Because $\tau = \det X_P > 0$, $X_P$ is invertible. Define $S := \sqrt{\tau}\, X_P^{-1} S_0$; then $\det S = \tau \cdot \tau^{-1} \cdot 1 = 1$, so $S \in \mathrm{Sp}(2, \mathbb{R})$ and $X_P S S^T X_P^T = \tau S_0 S_0^T = \frac{\tau}{y} Y_P$. Set $\mathcal{V}_T$ to be the 1-mode Gaussian unitary $(S^{-1}, 0)$ and define $\mathcal{M}_T$ with displacement $c_P(T)$ and
$$X_{\mathcal{M}} := \eta_0^{-1/2} X_P S = \sqrt{\frac{\tau}{\eta_0}}\, S_0, \qquad Y_{\mathcal{M}} := Y_P - \frac{y_0}{\eta_0} X_P S S^T X_P^T = \left(y - \frac{\tau}{\eta_0} y_0\right) S_0 S_0^T.$$
Composition $\mathcal{M}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{V}_T$ reproduces $(X_P, Y_P, c_P)$ identically. Moreover, $\det X_{\mathcal{M}} = \tau / \eta_0 \in (0, 1]$, and conjugating $Y_{\mathcal{M}}$ by $S_0^{-1} \in \mathrm{Sp}(2, \mathbb{R})$ and applying (7.6) gives
$$S_0^{-1} Y_{\mathcal{M}} S_0^{-T} = \left(y - \frac{\tau}{\eta_0} y_0\right) I_2 \ge \left(1 - \frac{\tau}{\eta_0}\right) I_2 \ge i(1 - \det X_{\mathcal{M}})\Omega_1,$$
so $\mathcal{M}_T$ is CPTP, proving (7.2). Inequality (7.3) follows immediately from (7.1)–(7.2) and data processing. $\square$

---

## 8. Discussion: Sharpness, Attainment vs. Approach, Relation to Prior Work, and Remaining Open Question

### 8.1 Relation to Prior Literature
- **Jacobs (2013/2014) [Jac13]:** Posed Problem 10 (*"Show that linear networks cannot perform quantum error-correction"*) along with Problems 12, 13, and 15 on time-dependent control, direct vs. field-mediated coupling, and noisy controllers. Our framework simultaneously accommodates time-dependent quadratic Hamiltonians, both direct and field-mediated couplings, and noisy controllers.
- **Niset, Fiurášek, and Cerf (2009) [NFC09]:** Proved that discrete-time Gaussian encoding/decoding around $n$ parallel copies of a single-mode Gaussian channel cannot reduce $D[\Phi]$, and asked at the end of their paper whether a Gaussian no-go theorem holds for quantum capacity $Q$. Theorem 2 extends the NFC degradation bound to arbitrary continuous-time Markovian SLH coherent-feedback networks and all $k \ge 1$ modes (including arbitrary non-Gaussian inputs via $Q_\Theta$ and $E_N$), while Corollary 1 and Theorem 3 answer the quantum capacity no-go question directly for pure loss/amplification (all $k \ge 1$) and all phase-insensitive noise regimes ($k = 1$).
- **Yamamoto (2014) [Yam14]:** Proved that coherent feedback can engineer a linear decoherence-free subsystem (DFS) [Yam14, Sec. VI.D, Eq. (56)] when noise enters only through correlated input-output ports (and cannot be done by measurement-based feedback). As explicitly anticipated in the statement of PC-359, adding uniform independent mode noise $\gamma > 0$ from inaccessible local baths on every plant and controller storage mode destroys passive DFS cancellation (verified explicitly in `verify_pc359.py` on Yamamoto's Eq. (56) network).
- **Namiki, Gittsovich, Guha, and Lütkenhaus (2014) [NGGL14] and Ahmed & Smith (2026) [AS26]:** Proved discrete-time no-go theorems for Gaussian channels / Gaussian repeaters interleaved between pure-loss segments (using discrete Gaussian channel factorization [NGGL14] and fractional extendibility [AS26]). Our Theorem 1 works directly in **continuous time** with zero Trotterization, requires no assumptions on invertibility of $X_P(T)$, handles arbitrary time-dependent multi-mode coherent-feedback SLH networks and controller initial states, and extends beyond pure loss to the full two-parameter family $(\gamma_-, \gamma_+)$ of phase-insensitive Markovian Gaussian noise via the universal bilateral sandwich $\mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T$.

### 8.2 Sharpness of Hypotheses and Attainment vs. Approach Under Direct Evolution
Every hypothesis in Lemma 1 is necessary:
1. **Noiseless or lower-noise controller modes:** If $m \ge k$ controller modes have noise rate $\gamma_C < \gamma_P$, a fast quadratic SWAP Hamiltonian ($H_{\text{swap}} \propto i(a_P^\dagger a_C - a_P a_C^\dagger)$) transfers the plant state into the lower-noise controller, stores it there, and swaps it back at time $T$, achieving capacity matching $\gamma_C$ rather than $\gamma_P$.
2. **Correlated port noise only (no independent inaccessible local baths):** Yamamoto's type-1 coherent-feedback controller [Yam14, Eq. (56)] cancels the port coupling on the antisymmetric mode $v^T(\hat{x}_P - \hat{x}_C)$, creating a noiseless DFS with infinite capacity.
3. **Finite propagation delays (non-Markovian loops):** An optical fiber delay line of duration $\tau_{\text{delay}} > 0$ with zero loss acts as an ideal noiseless bosonic quantum memory outside the Markovian SLH zero-delay limit [GJ09b, Sec. 4].
4. **Temporally entangled (non-white-noise) external input fields:** If the noiseless propagating input field is allowed cross-time entanglement across $[0, T]$ (violating independent increments), a pre-shared two-mode squeezed vacuum wavepacket $(E_1, E_2)$ arriving at $t \approx 0$ and $t \approx T$ allows all-linear teleportation in which the commuting Bell quadratures $(q_P - q_{E_1})$ and $(p_P + p_{E_1})$ are linearly QND-amplified with gain $G \gg 1$ into two noisy controller modes during $[0, T]$ (suffering only $O(G^{-2})$ relative added noise) and then linearly applied to displace $E_2$ at $t \approx T$, driving $\Phi_T \to \mathrm{id}$ ($D[\Phi_T] \to 0$, $Q(\Phi_T) \to \infty$) as $r, G \to \infty$.
5. **Non-Gaussian resources or trace-decreasing post-selection:** Non-Gaussian encodings (e.g., GKP codes) or heralded probabilistic post-selection lie outside linear Gaussian CPTP dynamics.

**Which bounds unassisted direct evolution attains, approaches, or leaves strict:** Setting $m = 0$, $H_{\text{net}} = 0$, $L_{\text{net}} = 0$ yields $\Phi_T = \mathcal{E}_{\text{direct}, T}^{\otimes k}$ ($X_P = \sqrt{\eta_0}\, I_{2k}$, $Y_P = y_0 I_{2k}$, $c_P = 0$). Specifically:
- **Attained with exact equality by $\Phi_T = \mathcal{E}_{\text{direct}, T}^{\otimes k}$:**
  - *Theorem 1 (Eq. (4.1)):* attained with trivial unitaries and middle channel ($\mathcal{U}_T = \mathcal{V}_T = \mathcal{K}_T = \mathrm{id}$) for $0 < T < T_{\text{EB}}$, and EB for $T \ge T_{\text{EB}}$.
  - *Corollary 1 (Eqs. (5.1)–(5.3)):* exact equality $\mathcal{C}(\Phi_T) = \mathcal{C}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$ under pure loss and pure amplification.
  - *Theorem 2(1) (Eq. (6.1)):* exact matrix tightness ($\lambda_{\min}\big(Y_P - i p_{\text{direct}}(T)(\Omega_P + X_P \Omega_P X_P^T)\big) = 0$) for all $0 < T \le T_{\text{EB}}$; strictly positive for $T > T_{\text{EB}}$ (since $y_0 > 1 + \eta_0$ while $p_{\text{direct}}(T) = 1$).
  - *Theorem 2(2) (Eq. (6.2)):* exact equality $D[\mathcal{E}_{\text{direct}, T}] = p_{\text{direct}}(T)^2$ for all $T > 0$.
  - *Theorem 2(4) (Eq. (6.4), channel comparison):* exact equality $Q_\Theta(\Phi_T) = Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = -k \log_2 p_{\text{direct}}(T)$ for all $T > 0$.
  - *Theorem 2(5) (Eq. (6.6), pre-threshold):* exact equality for pure loss ($\gamma_+ = 0$, attaining $Q(\mathcal{A}_{g(T)}^{\otimes k})$), pure amplification ($\gamma_- = 0$, attaining $Q(\mathcal{B}_{1/h(T)}^{\otimes k})$), and the zero-capacity region $0 < g(T) \le 1/2$ ($0 = 0$).
  - *Theorem 3 (Eqs. (7.1)–(7.3), $k = 1$):* attained with trivial factors and exact equality $\mathcal{C}(\Phi_T) = \mathcal{C}(\mathcal{E}_{\text{direct}, T})$ for all $\mathcal{C} \in \{Q, Q_2, P, P_2\}$, all $(\gamma_-, \gamma_+)$, and all $T > 0$.
- **Approached strictly from below (for $0 < T < T_{\text{EB}}$) and attained (for $T \ge T_{\text{EB}}$):**
  - *Theorem 2(3) and (4) (state-level logarithmic negativity bounds, Eqs. (6.3) and (6.5)):* for $0 < T < T_{\text{EB}}$, $E_N((\mathrm{id}_{R^k} \otimes \mathcal{E}_{\text{direct}, T}^{\otimes k})(\psi_r^{\otimes k})) = -k \log_2 \lambda_-(r)$ approaches $-k \log_2 p_{\text{direct}}(T) = E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ strictly from below as $r \to \infty$ (and likewise the diamond/cb-norm supremum defining $Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ is approached in the $r \to \infty$ TMSV limit); for $T \ge T_{\text{EB}}$, equality $E_N = 0$ is attained on every input state.
- **Strict upper bounds in general on $\mathcal{E}_{\text{direct}, T}^{\otimes k}$:**
  - The capacity-to-transpose-norm inequality $Q(\mathcal{E}_{\text{direct}, T}^{\otimes k}) \le Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ in Eq. (6.4) is strict whenever $Q(\mathcal{E}_{\text{direct}, T}) > 0$ (e.g., for pure loss with $1/2 < \eta < 1$, $\log_2\frac{\eta}{1-\eta} < \log_2\frac{1+\eta}{1-\eta}$), becoming equality $0 = 0$ for $T \ge T_{\text{EB}}$.
  - The pre-threshold factor bound Eq. (6.6) is in general strict when both $\gamma_- > 0$ and $\gamma_+ > 0$ with $g(T) > 1/2$, because $\mathcal{E}_{\text{direct}, T} = \mathcal{A}_{g(T)} \circ \mathcal{B}_{1/h(T)}$ combines both nontrivial attenuation ($g(T) < 1$) and nontrivial amplification ($h(T) < 1$).

### 8.3 Open Edge Case ($k \ge 2$ Strict Thermal/Additive Noise Quantum Capacity)
For $k \ge 2$ plant modes under strict thermal loss, classical additive noise, or thermal amplification ($\gamma_- > 0$ and $\gamma_+ > 0$ simultaneously) in the pre-threshold intermediate window $g(T) > 1/2$ (which implies $0 < T < T_{\text{EB}}$), we have proved:
- the exact universal sandwich factorization $\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T$ (Theorem 1),
- the exact multimode Gaussian and non-Gaussian logarithmic negativity bound $E_N((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})) \le E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (Theorem 2),
- the exact Holevo–Werner transpose-capacity bound $Q_\Theta(\Phi_T) \le Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (Theorem 2),
- and the pre-threshold upper bound $Q(\Phi_T) \le \min\!\big(Q(\mathcal{A}_{g(T)}^{\otimes k}), Q(\mathcal{B}_{1/h(T)}^{\otimes k}), Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})\big)$ (Eq. (6.6)), including exact vanishing $Q(\Phi_T) = 0$ for $0 < g(T) \le 1/2$ (and EB / zero capacity for $T \ge T_{\text{EB}}$).

Whether the direct quantum-capacity inequality $Q(\Phi_T) \le Q(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (and likewise $Q_2, P, P_2$) also holds for $k \ge 2$, $\gamma_- > 0, \gamma_+ > 0$, and $g(T) > 1/2$ remains open: $Q(\mathcal{E}_{\text{direct}, T})$ itself has no known closed-form expression for $\bar{n} > 0$, and numerical SDP tests indicate that an arbitrary intermediate $k=2$ Gaussian channel $\mathcal{K}$ inside $\mathcal{A}_g^{\otimes 2} \circ \mathcal{K} \circ \mathcal{B}_{1/h}^{\otimes 2}$ does not always admit a two-sided Gaussian factorization $\mathcal{M} \circ (\mathcal{A}_g \circ \mathcal{B}_{1/h})^{\otimes 2} \circ \mathcal{N}$ (unlike $k = 1$, where Theorem 3 establishes exact one-sided unitary factorization). Consequently, this analytical work constitutes **partial progress** on the full open problem PC-359 (while `submission/Solution.lean` completely proves the registered V1 single-mode pure-loss Lean statement).

---

## References (All Opened and Verified)

- **[Jac13]** K. Jacobs, *Twenty open problems in quantum control*, arXiv:1304.0819v3 (2014), Problem 10 (p. 6). https://arxiv.org/abs/1304.0819
- **[NFC09]** J. Niset, J. Fiurášek, and N. J. Cerf, *A No-Go Theorem for Gaussian Quantum Error Correction*, Phys. Rev. Lett. **102**, 120501 (2009), arXiv:0811.3128v1. https://arxiv.org/abs/0811.3128
- **[HW01]** A. S. Holevo and R. F. Werner, *Evaluating capacities of bosonic Gaussian channels*, Phys. Rev. A **63**, 032312 (2001), arXiv:quant-ph/9912067v1. https://arxiv.org/abs/quant-ph/9912067
- **[GJ09a]** J. Gough and M. R. James, *The Series Product and Its Application to Quantum Feedforward and Feedback Networks*, IEEE Trans. Autom. Control **54**, 2530–2544 (2009), arXiv:0707.0048v3. https://arxiv.org/abs/0707.0048
- **[GJ09b]** J. Gough and M. R. James, *Quantum Feedback Networks: Hamiltonian Formulation*, Commun. Math. Phys. **287**, 1109–1132 (2009), arXiv:0804.3442v3. https://arxiv.org/abs/0804.3442
- **[Yam14]** N. Yamamoto, *Coherent versus measurement feedback: Linear systems theory for quantum information*, Phys. Rev. X **4**, 041029 (2014), arXiv:1406.6466v2. https://arxiv.org/abs/1406.6466
- **[NGGL14]** R. Namiki, O. Gittsovich, S. Guha, and N. Lütkenhaus, *Gaussian-only regenerative stations cannot act as quantum repeaters*, Phys. Rev. A **90**, 062316 (2014), arXiv:1410.0716v1. https://arxiv.org/abs/1410.0716 | https://link.aps.org/doi/10.1103/PhysRevA.90.062316
- **[AS26]** R. G. Ahmed and G. Smith, *No-Go Theorem for Gaussian Quantum Repeaters from Fractional Extendibility*, Phys. Rev. Lett. (2026), arXiv:2606.05097v2. https://arxiv.org/abs/2606.05097
