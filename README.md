# Composable Device Authentication with Quantum and Hybrid Physical Unclonable Functions (PC-13373)

**Author:** Bo Chen (University of Hong Kong)

This repository provides a complete mathematical resolution, pure Python 3 standard-library verification suite, and Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization for OpenRSI Physics Problem `PC-13373` (*Composable device authentication with quantum and hybrid PUFs*), posed from Battarbee, Goswami, Kashefi, and Doosti (`arXiv:2606.30636`, 2026).

## Main Results

We establish a complete Constructive Cryptography characterization across all five two-party hardware-assisted device-authentication protocols surveyed in Section 5 of `arXiv:2606.30636`:

1. **Filtered Ideal Resource and Virtual-Device Coupling (`Theorems 1–2`)**: Defines the Maurer-Renner filtered ideal device-authentication resource $(\mathcal{A}_{\mathrm{auth}}^{(B, \mu)}, \bot_E^{(\eta_c)})$ specifying private enrollment-budget encapsulation, deterministic active verification delivery, passive honest filter $\bot_E^{(\eta_c)}$, one-to-one live session inference, adversary denial-of-service / timing capabilities, and arbitrary composition preservation, together with a general virtual-device internal-emulation coupling bound.
2. **Composable Security Under Single-Use Challenge Consumption (`Theorems 3–4`)**: Proves explicit non-asymptotic simulation-error and passive completeness-defect bounds for single-round and $T$-session single-use `HLPUF` (including the exact Bloch eigenvalue bound $\lambda_\delta = \frac{1}{2} + \delta\sqrt{\frac{1+4\delta^2}{2}}$, an application of the optimal $(3/4)^m$ two-copy Wiesner/BB84 counterfeiting bound of Molina, Vidick, and Watrous (`arXiv:1202.4010`, Theorem 1) with an elementary Choi sum-of-squares certificate, and the $q_P$-query mutual-authentication bound $(T+q_P)2^{-m} + T\binom{q_P}{2}(3/4)^m$), `qPUF hrv-id` (challenge-conditioned Haar unitary averaging for GSWAP and correlated $M$-copy SWAP $T(2^{-M} + (1 - 2^{-M})\frac{d_E+N}{D})^N$), `qPUF lrv-id` (hybrid trace-distance bound $\frac{N(2d_E+N-1)}{D} \le N\sqrt{(d_E+N)/D}$ plus hypergeometric trap verification), and offline entanglement-based hybrid PUF authentication (Uhlmann-Fuchs-van de Graaff active soundness bounds for ideal, independent noisy, and correlated noisy Bell pairs, explicit passive completeness defects $\eta_c = 0$ for ideal pairs, $\eta_c^{\mathrm{ind}} \le 1 - (1-\epsilon)^m$ for independent noisy pairs, and $\eta_c^{\mathrm{joint}} \le \epsilon_{\mathrm{tot}}$ for correlated noisy pairs, challenge-reuse preservation under ideal Bell pairs, and $((3+4\delta^2)/4)^m$ active challenge-substitution error).
3. **Three Composable Impossibility Theorems (`Theorems 5–7`)**:
   - **Refutation of `HLPUF` challenge reusability (`Theorem 5`)**: Adapts the adaptive Quantum-Zeno / bomb-testing attack on reused BB84 states in Wiesner's quantum money (Brodutch, Nagaj, Sattath, and Unruh, `arXiv:1404.1507`) to construct a two-stage Quantum Zeno coherent distinguisher extracting all $4m$ secret bits across $k = 2R = O(m/\eta)$ reused sessions with zero-abort probability at least $(\cos^2\frac{\pi}{2R})^{2mR} \ge 1 - \frac{\pi^2 m}{2R}$, achieving distinguishing advantage $\ge 1 - \eta$ even at $\delta = 0$ and refuting Theorem 6 of Chakraborty et al. (*Quantum* **7**, 1014, 2023).
   - **Pauli-unmasking equivalence and stateless `Online HEPUF` failure (`Theorem 6`)**: Proves that applying $(XZ)^{b_j}$ to each transmitted qubit of `Online HEPUF` (*Quantum Sci. Technol.* **11**(4), 045064, 2026, `arXiv:2504.11552`, Protocol 2) deterministically yields pure BB84 states $|\phi(y^1_j(x), y^2_j(x))\rangle$, allowing $2r$ stateless chosen-challenge queries to recover $(y^1(x), y^2(x))$ with probability $(1 - 2^{-(r-1)})^m \ge 1 - m 2^{-(r-1)}$ even at $\delta = 0$, while stateful one-time challenge blacklisting at both parties restores composable security.
   - **Key-recovery collapse of stateless `HEPUF`-authenticated QKD (`Theorem 7`)**: Proves that in *Phys. Rev. Research* **8**(4), L042024 (2026, `arXiv:2605.04650`, Protocol 1), $2rN$ remote post-authentication network queries to Bob's online stateless prover module on the publicly transmitted challenges $x_1, \dots, x_N$ recover the full $2Nm$-bit raw key and derived Wegman-Carter authentication key $K_{\mathrm{AUT}}$ with probability $(1 - 2^{-(r-1)})^{Nm} \ge 1 - Nm 2^{-(r-1)}$ even at $\delta = 0$ (exceeding $0.99848$ at Table I parameters $m = 44, N = 290, r = 24$, with linear Bernoulli lower bound $1046981/1048576 > 0.99847$).

## One-to-One Correspondence Between Prose Claims and Lean 4 Declarations

All 14 formal theorems in `lean/PC13373ComposablePUF.lean` compile under `leanprover/lean4:v4.35.0` with `-DwarningAsError=true` and depend solely on standard foundations (`[propext, Classical.choice, Quot.sound]`). While $D$-dimensional Haar expectation, $m$-fold operator tensorization, and Uhlmann trace-distance steps are proved analytically in `PROOF.md` and `paper.pdf` and cross-checked in `verify_pc13373.py`, Lean 4 machine-checks the 14 formal declarations below:

| Manuscript Theorem | Lean 4 Declaration (`lean/PC13373ComposablePUF.lean`) | Formalized Statement Scope |
| :--- | :--- | :--- |
| Theorem 1 (part a) | `PC13373.thm1_composition_preservation` | Error bound $\varepsilon$ preserved inside any outer protocol context |
| Theorem 1 (part b) | `PC13373.thm1_triangle_composition` | Triangle inequality $\varepsilon_1 + \varepsilon_2$ for multi-step replacement |
| Theorem 2 (part a) | `PC13373.thm2a_ideal_auth_live_soundness` | Exact deterministic live-credit, stale-activation, and mutual-token invariants of $\mathcal{A}_{\mathrm{auth}}$ |
| Theorem 2 (part b) | `PC13373.thm2b_virtual_emulation_coupling` | Discrete coupling bound $|\mathbb{E}[X_{\mathrm{real}}] - \mathbb{E}[X_{\mathrm{ideal}}]| \le \Pr[\mathsf{Bad}]$ |
| Theorem 3 (part 1) | `PC13373.thm3a_bloch_forging_bound_and_attainment` | Exact Bloch bound $\frac{1}{2}+\delta\sqrt{(1+4\delta^2)/2}$ and pure-state attainment |
| Theorem 3 (part 2) | `PC13373.thm3b_hlpuf_cloning_choi_bound_and_attainment` | Exact $\frac{3}{8}I_8 - M \succeq 0$ SOS bound and two-Kraus equatorial CPTP attainment $\frac{3}{4}$ |
| Theorem 3 (part 3) | `PC13373.thm3c_hlpuf_single_use_composable_error` | Single-round ($T=1$) and $T$-session unilateral / $\binom{q_P}{2}$-pair mutual `HLPUF` bounds |
| Theorem 4 (part 1) | `PC13373.thm4a_qpuf_hrv_haar_complement_and_gswap` | Haar-complement $(d_E+1)/D$, GSWAP monotonicity, and $M$-copy SWAP convexity bound |
| Theorem 4 (part 2) | `PC13373.thm4b_qpuf_lrv_hypergeometric_bound` | Hypergeometric trap-subset identity and $2^{-c}$ exponential bound |
| Theorem 4 (part 3) | `PC13373.thm4c_offline_bell_basis_independence_and_substitution` | Bell transcript basis-independence and $((3+4\delta^2)/4)^m$ substitution bound |
| Theorem 5 | `PC13373.thm5_hlpuf_reuse_zeno_impossibility` | Two-stage Quantum Zeno fixed point, orthogonal readout, and $\ge 1 - \frac{\pi^2 m}{2R}$ bound |
| Theorem 6 (part 1) | `PC13373.thm6a_online_hepuf_pauli_unmasking` | Exact branch probability $\frac{1}{2}$ and $(XZ)^b$ pure BB84 fidelity $1$ on all 8 branches |
| Theorem 6 (part 2) | `PC13373.thm6b_online_hepuf_stateless_impossibility` | Chosen-challenge recovery bound $(1 - 2^{-(r-1)})^m \ge 1 - m 2^{-(r-1)}$ |
| Theorem 7 | `PC13373.thm7_hepuf_qkd_key_recovery_attack` | Full $2Nm$-bit `HEPUF-QKD` key-recovery bound $(1 - 2^{-(r-1)})^{Nm} \ge 1 - Nm 2^{-(r-1)}$ |

## Repository Manifest

- `PROOF.md`: Self-contained mathematical proof of Theorems 1–7.
- `paper.tex` and `paper.pdf` (mirrored at `paper/main.tex` and `paper/main.pdf`): Publication manuscript compiled with deterministic metadata-omitted PDF output.
- `AI_TRAJECTORY.md` and `trace/session_trace.jsonl`: Sanitized chronological AI trajectory summary and session event log.
- `verify_pc13373.py` and `check_output.txt`: Pure Python 3 standard-library verification script (`< 1s` runtime, compatible with Python 3.9+ under `-I -B -W error`) including six negative tamper controls and reference output.
- `lean/PC13373ComposablePUF.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, and `lean_verification.log`: Lean 4 (`v4.35.0`) formalization, Lake manifest and configuration, and build log.
- `CITATION.cff` and `SHA256SUMS`: Citation metadata and SHA-256 checksum manifest.

## Reproduction Instructions

1. **Python Standard-Library Verification**:
   ```bash
   python3 -I -B -W error verify_pc13373.py
   ```
   Compare standard output against `check_output.txt`.

2. **Lean 4 (`v4.35.0`) Formal Verification**:
   ```bash
   cd lean && lake build
   lake env lean -DwarningAsError=true PC13373ComposablePUF.lean
   ```
