# PC-359: Active Quantum Error Correction in Linear Field-Mediated Networks

**Problem:** [PC-359 — Active quantum error correction in linear field-mediated networks](https://openrsi.foundation/openrsi-physics/#commons/p/PC-359) (Founding Collection, Quantum Information, posed 2013)  
**Classification:** **Partial progress** on the full open problem PC-359 (accompanied by a complete machine-checked Lean 4.35.0 proof of the registered V1 single-mode pure-loss statement `coherent_feedback_entanglement_degradation` in `submission/Solution.lean`).

## Result Summary

We establish **partial progress** on the full open problem PC-359 via a self-contained, continuous-time analytical proof (with zero Trotterization) for Markovian linear bosonic input-output networks in the **ordinary Hudson–Parthasarathy / Gough–James SLH framework (scalar unitary scattering)** with $k \ge 1$ plant modes, an arbitrary finite number $m \ge 0$ of controller modes, time-dependent at-most-quadratic Hamiltonians, affine-linear port couplings, arbitrary well-posed zero-delay coherent-feedback loops, Gaussian initial controller state and Gaussian white-noise (independent-increment) external input fields statistically independent of the initial storage modes, Lebesgue-integrable reduced drift and diffusion on $[0, T]$, and uniform phase-insensitive Markovian Gaussian noise from $N = k + m$ **independent, inaccessible local baths**:
$$\mathcal{L}_{\text{noise}}(\rho) = \gamma_- \sum_{j=1}^{k+m} \mathcal{D}[a_j](\rho) + \gamma_+ \sum_{j=1}^{k+m} \mathcal{D}[a_j^\dagger](\rho) \qquad (\gamma_-, \gamma_+ \ge 0,\; \sigma := \gamma_- + \gamma_+ > 0,\; \delta := \gamma_- - \gamma_+).$$

Defining $g(T) := \max\!\big(0, \frac{\gamma_- e^{-\delta T} - \gamma_+}{\delta}\big)$ (or $\max(0, 1 - \kappa T)$ when $\delta = 0$), $h(T) := e^{\delta T} g(T)$, $T_{\text{EB}} := \inf\{T > 0 : g(T) = 0\}$, and $p_{\text{direct}}(T) := \min\!\big(1, \frac{\sigma}{\delta}\tanh(\frac{\delta T}{2})\big)$ (or $\min(1, \kappa T)$ when $\delta = 0$), the reduced $k$-mode plant channel $\Phi_T$ satisfies:

1. **Universal Bilateral Sandwich Factorization (Theorem 1, all $k \ge 1, m \ge 0$, all $\gamma_\pm$):**
   - For $0 < T < T_{\text{EB}}$, $\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{g(T)}^{\otimes k} \circ \mathcal{K}_T \circ \mathcal{B}_{1/h(T)}^{\otimes k} \circ \mathcal{V}_T$, where $\mathcal{U}_T, \mathcal{V}_T$ are $k$-mode Gaussian unitaries and $\mathcal{K}_T$ is a $k$-mode CPTP Gaussian channel.
   - For $T \ge T_{\text{EB}}$, $\Phi_T$ is explicitly entanglement-breaking (measure-and-prepare, even for singular $X_P(T)$).
2. **Exact Full-Capacity No-Go for Pure Loss and Pure Amplification (Corollary 1, all $k \ge 1, m \ge 0$, arbitrary Gaussian or non-Gaussian inputs):**
   - Pure loss ($\gamma_- = \gamma > 0, \gamma_+ = 0$): $\Phi_T = \mathcal{U}_T \circ \mathcal{A}_{e^{-\gamma T}}^{\otimes k} \circ \mathcal{N}_T$, hence $\mathcal{C}(\Phi_T) \le \mathcal{C}(\mathcal{A}_{e^{-\gamma T}}^{\otimes k})$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$, and $Q(\Phi_T) = 0$ for $T \ge \frac{\ln 2}{\gamma}$.
   - Pure amplifier ($\gamma_- = 0, \gamma_+ = \gamma > 0$): $\Phi_T = \mathcal{M}_T \circ \mathcal{B}_{e^{\gamma T}}^{\otimes k} \circ \mathcal{V}_T$, hence $\mathcal{C}(\Phi_T) \le \mathcal{C}(\mathcal{B}_{e^{\gamma T}}^{\otimes k})$ for every $\mathcal{C} \in \{Q, Q_2, P, P_2\}$.
3. **Exact Niset–Fiurášek–Cerf Degradation, Multimode Logarithmic Negativity, and Holevo–Werner $Q_\Theta$ No-Go (Theorem 2, all $k \ge 1, m \ge 0$, all $\gamma_\pm$):**
   - $Y_P(T) \ge i\, p_{\text{direct}}(T)\big(\Omega_P + X_P(T)\Omega_P X_P(T)^T\big)$.
   - For $k = 1$: $D[\Phi_T] \ge p_{\text{direct}}(T)^2 = D[\mathcal{E}_{\text{direct}, T}]$.
   - For all $k \ge 1$: $E_N((\mathrm{id}_R \otimes \Phi_T)(\rho_{RP})) \le -k \log_2 p_{\text{direct}}(T) = E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ for every (Gaussian or non-Gaussian) bipartite state $\rho_{RP}$, and $Q(\Phi_T) \le Q_\varepsilon(\Phi_T) \le Q_\Theta(\Phi_T) \le Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = -k \log_2 p_{\text{direct}}(T)$ (with the direct-channel equalities proved directly via the two-mode squeezed vacuum probe limit $r \to \infty$).
   - For all $k \ge 1$: in the pre-threshold regime $0 < T < T_{\text{EB}}$, $Q(\Phi_T) \le \min\{Q(\mathcal{A}_{g(T)}^{\otimes k}), Q(\mathcal{B}_{1/h(T)}^{\otimes k}), Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k})\}$, giving $Q(\Phi_T) = 0$ whenever $0 < g(T) \le 1/2$; for $T \ge T_{\text{EB}}$, $\Phi_T$ is entanglement-breaking and $\mathcal{C}(\Phi_T) = 0$ for all $\mathcal{C} \in \{Q, Q_2, P, P_2\}$.
4. **Exact Single-Mode Direct-Channel Factorization for All Thermal & Additive Noise (Theorem 3, $k = 1$, all $m \ge 0$, all $\gamma_\pm$):**
   - $\Phi_T$ is either entanglement-breaking ($T \ge T_{\text{EB}}$ or $\det X_P \le 0$), or factorizes as $\mathcal{U}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{N}_T$ ($\det X_P \ge \eta_0$) or $\mathcal{M}_T \circ \mathcal{E}_{\text{direct}, T} \circ \mathcal{V}_T$ ($0 < \det X_P \le \eta_0$), proving $\mathcal{C}(\Phi_T) \le \mathcal{C}(\mathcal{E}_{\text{direct}, T})$ for $\mathcal{C} \in \{Q, Q_2, P, P_2\}$ and arbitrary inputs even when $Q(\mathcal{E}_{\text{direct}, T})$ has no closed form.

### Exact Scope of Proved Capacity Comparisons & Remaining Open Case (Partial Progress)
- **Proved direct capacity comparisons** $\mathcal{C}(\Phi_T) \le \mathcal{C}(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ ($\mathcal{C} \in \{Q, Q_2, P, P_2\}$, arbitrary Gaussian or non-Gaussian inputs):
  1. All $k \ge 1$ under pure loss ($\gamma_- > 0, \gamma_+ = 0$) and pure amplification ($\gamma_- = 0, \gamma_+ > 0$) (Corollary 1);
  2. Single-mode ($k = 1$) under all phase-insensitive regimes ($\gamma_-, \gamma_+ \ge 0, \sigma > 0$) (Theorem 3);
  3. All $k \ge 1$ and all $(\gamma_-, \gamma_+)$ for $g(T) \le 1/2$ ($Q(\Phi_T) = 0$) and $T \ge T_{\text{EB}}$ (EB, all capacities $= 0$) (Theorems 1–2).
- **Remaining open case:** For **$k \ge 2$ plant modes** when **both noise rates are strictly positive ($\gamma_- > 0$ and $\gamma_+ > 0$)** and **$g(T) > 1/2$**, we prove the universal bilateral sandwich factorization (Theorem 1), exact multimode $E_N$ and Holevo–Werner $Q_\Theta$ bounds (Theorem 2), and the pre-threshold factor bound Eq. (6.6), whereas the direct capacity comparison $Q(\Phi_T) \le Q(\mathcal{E}_{\text{direct}, T}^{\otimes k})$ (and likewise $Q_2, P, P_2$) remains open (see `proof.md`, Section 8.3).
- **Hypotheses & sharpness:** Lower-noise controller modes ($\gamma_C < \gamma_P$), correlated port noise without independent inaccessible local baths (Yamamoto's DFS), finite noiseless propagation delays, temporally entangled (non-white-noise) external input fields, and non-Gaussian operations / post-selection all lie outside Lemma 1 and admit explicit counterexamples (see `proof.md`, Section 8.2, which also specifies precisely which bounds unassisted direct evolution attains vs. approaches in the infinite-squeezing limit).
- **Machine-Checked Lean 4 Formalization (`submission/Solution.lean`):** We provide a complete, zero-`sorry` Lean 4.35.0 proof of the registered PC-359 Lean statement `coherent_feedback_entanglement_degradation` (single-mode entanglement-degradation bound for Yamamoto's time-independent type-1 coherent feedback loop with arbitrary $n$ controller modes, $m$ incident vacuum field modes, arbitrary Gaussian controller covariance $V + i J_n \succeq 0$, and uniform pure loss $\gamma > 0$ over $t > 0$):
  $$(1 - \eta)^2 (1 + \det X)^2 \le (1 + \eta)^2 \det Y, \qquad \eta = e^{-\gamma t}.$$
  Verified locally with Lean 4.35.0 (`eb6cafb7`), pinned Mathlib (`56a00585`), pinned Physlib (`4a0b4acf`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), and `lake comparator` (`Lean default kernel accepts the solution` / `Your solution is okay!`; full transcript in `check_output.txt`).

## Method

1. **Ordinary SLH Feedback Reduction (Lemma 1):** Eliminate all well-posed zero-delay internal feedback loops for ordinary unitary scattering via Gough–James feedback reduction to obtain a time-dependent Gaussian GKSL covariance ODE $\dot{V} = A V + V A^T + D$ with integrable $A = A_{\text{net}} - \frac{\delta}{2} I$, $D = D_{\text{net}} + \sigma I$, and complete-positivity certificates $P_{\text{net}} = D_{\text{net}} + i(A_{\text{net}}\Omega + \Omega A_{\text{net}}^T) \ge 0$, $\overline{P_{\text{net}}} \ge 0$.
2. **Master Symplectic Integral Identity (Lemma 2):** Integrate $\frac{d}{d\tau}\big(w(\tau) X(T, \tau) i\Omega X(T, \tau)^T\big)$ on $[0, T]$ against three exact scalar weights $(w_B, w_A, w_W)$ forming an exact partition of unity $w_B(\tau) - w_A(\tau) + w_W(\tau) \equiv 1$ to decompose $Y(T) = M_B^*(T) + \widehat{M}_A^*(T) + W^*(T)$ directly in continuous time.
3. **Schur-Complement Controller Elimination (Lemma 3) & Williamson Decomposition:** Eliminate the $m$ controller modes with arbitrary Gaussian initial state $V_C(0) \ge i\Omega_C$ without assuming invertibility of $X_P(T)$, explicitly retaining the PSD Schur-complement remainder $R_A^* \ge 0$ in the augmented middle term $\widetilde{W}_P^* = W_P^* + R_A^*$, then extract the symplectic unitaries $\mathcal{U}_T, \mathcal{V}_T$ and CPTP middle channel $\mathcal{K}_T$.
4. **PPT / Holevo–Werner / Squeezed-Probe / $2 \times 2$ Minkowski Reductions (Theorems 2–3):** Deduce the exact PPT matrix inequality, Weyl inertia rank bound, Holevo–Werner twisted-positivity cb/diamond-norm upper bound together with the TMSV squeezed-probe lower bound proving $Q_\Theta(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = E_N^{\max}(\mathcal{E}_{\text{direct}, T}^{\otimes k}) = -k\log_2 p_{\text{direct}}(T)$, and exact $k=1$ one-sided unitary factorizations.
5. **Lean 4.35.0 Formalization (`submission/Solution.lean`):** Formalizes the single-mode pure-loss entanglement-degradation inequality directly via the exact block symplectic identity $A\Omega + \Omega A^T = -B J_m B^T - \gamma \Omega$, scalar exponential weight $w(u) = 1 - \frac{2\eta}{1+\eta} e^{\gamma u}$ on $[0, t]$, Fundamental Theorem of Calculus on the real quadratic form $u \mapsto w(u)\,\mathrm{Re}\langle z, E(u)(i\Omega)E(u)^T z\rangle$ combined with `ContinuousLinearMap.intervalIntegral_comp_comm`, convex-conjugation elimination of the Gaussian controller covariance $V$, and an elementary two-vector proof of the $2\times 2$ determinant lower bound $\det Y \ge \alpha^2$ (requiring zero spectral theorem or Williamson decomposition).

## Files

- `submission/Solution.lean` — Complete machine-checked Lean 4.35.0 proof of `coherent_feedback_entanglement_degradation` (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, accepted by `lake comparator`).
- `check_output.txt` — Recorded Lean 4.35.0 `#print axioms` and `lake comparator` verification transcript.
- `proof.md` — Self-contained analytical proof (**partial progress** on the full open problem: Lemmas 1–4, Theorems 1–3, Corollary 1, sharpness and attainment/approach analysis, open edge case, and references).
- `verify_pc359.py` — Deterministic SymPy + NumPy/SciPy verification script (symbolic identities, explicit Gough–James Redheffer star-product networks, Yamamoto DFS contrast, noiseless-controller SWAP sharpness test, 17 continuous-time DOP853/Van Loan stress suites across all 4 noise regimes, and bounded Powell adversarial optimization).
- `verify_output.txt` — Full recorded stdout of `verify_pc359.py`.
- `log.md` — Chronological plain-text work log documenting problem triage, analytical derivations, Lean formalization, review revisions, intermediate bugs/fixes, and verified runs.
- `LICENSE` — MIT License.

## Sources Used (All Opened and Verified)

- K. Jacobs, *Twenty open problems in quantum control*, arXiv:1304.0819v3 (2014), Problem 10 (p. 6): https://arxiv.org/abs/1304.0819
- J. Niset, J. Fiurášek, and N. J. Cerf, *A No-Go Theorem for Gaussian Quantum Error Correction*, Phys. Rev. Lett. **102**, 120501 (2009), arXiv:0811.3128v1: https://arxiv.org/abs/0811.3128
- A. S. Holevo and R. F. Werner, *Evaluating capacities of bosonic Gaussian channels*, Phys. Rev. A **63**, 032312 (2001), arXiv:quant-ph/9912067v1: https://arxiv.org/abs/quant-ph/9912067
- J. Gough and M. R. James, *The Series Product and Its Application to Quantum Feedforward and Feedback Networks*, IEEE Trans. Autom. Control **54**, 2530–2544 (2009), arXiv:0707.0048v3: https://arxiv.org/abs/0707.0048
- J. Gough and M. R. James, *Quantum Feedback Networks: Hamiltonian Formulation*, Commun. Math. Phys. **287**, 1109–1132 (2009), arXiv:0804.3442v3: https://arxiv.org/abs/0804.3442
- N. Yamamoto, *Coherent versus measurement feedback: Linear systems theory for quantum information*, Phys. Rev. X **4**, 041029 (2014), arXiv:1406.6466v2: https://arxiv.org/abs/1406.6466
- R. Namiki, O. Gittsovich, S. Guha, and N. Lütkenhaus, *Gaussian-only regenerative stations cannot act as quantum repeaters*, Phys. Rev. A **90**, 062316 (2014), arXiv:1410.0716v1: https://arxiv.org/abs/1410.0716 | https://link.aps.org/doi/10.1103/PhysRevA.90.062316
- R. G. Ahmed and G. Smith, *No-Go Theorem for Gaussian Quantum Repeaters from Fractional Extendibility*, Phys. Rev. Lett. (2026), arXiv:2606.05097v2: https://arxiv.org/abs/2606.05097

## Reproduction Commands

### Lean 4 Formal Proof

Inside the PC-359 Lean 4.35.0 project (with `Challenge.lean`, pinned Physlib `4a0b4acf`, and pinned Mathlib `56a00585`), place `submission/Solution.lean` as `Solution.lean` and run:

```bash
lake build Solution
printf 'import Solution\n#print axioms coherent_feedback_entanglement_degradation\n' | lake env lean --stdin
lake comparator --config comparator.json
```

### Python Symbolic & Numerical Verification

Requires Python 3.10+ with `numpy`, `scipy`, and `sympy`:

```bash
python3 -m venv .venv
.venv/bin/pip install numpy scipy sympy
.venv/bin/python verify_pc359.py
```

The script is fully deterministic (fixed PRNG seeds) and exits with status `0` if and only if all symbolic and numerical checks pass.
