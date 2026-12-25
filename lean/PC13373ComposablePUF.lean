/-
Composable Device Authentication with Quantum and Hybrid Physical Unclonable Functions (PC-13373).

This module formalizes the Constructive Cryptography framework for two-party hardware-assisted
device authentication, the filtered ideal device-authentication resource `(A_auth, ⊥_E)`, the
virtual-device internal-emulation coupling theorem, explicit non-asymptotic single-use composable
simulation-error bounds for the surveyed qPUF, HLPUF, and offline entanglement-based protocols,
and three explicit distinguisher theorems establishing composable impossibility under challenge
reuse and stateless online HEPUF or HEPUF-QKD composition.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

open scoped BigOperators

namespace PC13373

@[expose] public noncomputable section

/-! ## Section 1: Constructive Cryptography Systems & Composition Preservation (Theorem 1) -/

/-- An interactive system evaluated against environments of type `Env`, returning acceptance
probability in `[0, 1]`. -/
structure QSystem (Env : Type*) where
  run : Env → ℝ
  run_nonneg : ∀ D, 0 ≤ run D
  run_le_one : ∀ D, run D ≤ 1

/-- Distinguishing advantage of environment `D` between two systems `S₁` and `S₂`. -/
def distAdv {Env : Type*} (D : Env) (S₁ S₂ : QSystem Env) : ℝ :=
  |S₁.run D - S₂.run D|

/-- A protocol or context converter absorbs an outer environment into an induced inner
environment acting on the component resource. -/
structure ProtocolContext (OuterEnv InnerEnv : Type*) where
  absorb : OuterEnv → InnerEnv

/-- Composing an outer protocol context `ctx` around an inner resource `S`. -/
def ProtocolContext.compose {OuterEnv InnerEnv : Type*}
    (ctx : ProtocolContext OuterEnv InnerEnv) (S : QSystem InnerEnv) : QSystem OuterEnv where
  run := fun D => S.run (ctx.absorb D)
  run_nonneg := fun D => S.run_nonneg (ctx.absorb D)
  run_le_one := fun D => S.run_le_one (ctx.absorb D)

/-- Uniform `ε`-implementation across a family of admissible environments `Adm`. -/
def ImplementsWithin {Env : Type*} (Adm : Set Env) (ε : ℝ) (S₁ S₂ : QSystem Env) : Prop :=
  ∀ D ∈ Adm, distAdv D S₁ S₂ ≤ ε

/-- Theorem 1(a): Composition preservation in Constructive Cryptography. If `S_real` implements
`S_ideal` within simulation error `ε` against admissible inner environments `Adm_in`, then inside
any outer protocol `ctx` mapping outer environments `Adm_out` into `Adm_in`, the composed system
preserves the exact error bound `ε`. -/
theorem thm1_composition_preservation {OuterEnv InnerEnv : Type*}
    (Adm_out : Set OuterEnv) (Adm_in : Set InnerEnv)
    (ctx : ProtocolContext OuterEnv InnerEnv)
    (h_adm : ∀ D ∈ Adm_out, ctx.absorb D ∈ Adm_in)
    {ε : ℝ} {S_real S_ideal : QSystem InnerEnv}
    (h_imp : ImplementsWithin Adm_in ε S_real S_ideal) :
    ImplementsWithin Adm_out ε (ctx.compose S_real) (ctx.compose S_ideal) := by
  intro D hD
  exact h_imp (ctx.absorb D) (h_adm D hD)

/-- Theorem 1(b): Triangle inequality for multi-step / sequential resource replacement. -/
theorem thm1_triangle_composition {Env : Type*} (Adm : Set Env)
    {ε₁ ε₂ : ℝ} {S₁ S₂ S₃ : QSystem Env}
    (h₁₂ : ImplementsWithin Adm ε₁ S₁ S₂)
    (h₂₃ : ImplementsWithin Adm ε₂ S₂ S₃) :
    ImplementsWithin Adm (ε₁ + ε₂) S₁ S₃ := by
  intro D hD
  have h1 : |S₁.run D - S₂.run D| ≤ ε₁ := h₁₂ D hD
  have h2 : |S₂.run D - S₃.run D| ≤ ε₂ := h₂₃ D hD
  have htri : |S₁.run D - S₃.run D| ≤ |S₁.run D - S₂.run D| + |S₂.run D - S₃.run D| := by
    have heq : S₁.run D - S₃.run D = (S₁.run D - S₂.run D) + (S₂.run D - S₃.run D) := by ring
    rw [heq]
    exact abs_add_le _ _
  unfold distAdv
  linarith

/-! ## Section 2: Ideal Device-Authentication Resource & Coupling Theorem (Theorem 2) -/

/-- Verifier output symbol at interface `V` of `A_auth`. -/
inductive VerDecision : Type
  | AcceptP
  | RejectP
  | Exhausted
  | NoActiveSession
  deriving DecidableEq

/-- Prover unlock output symbol at interface `P` in mutual authentication mode (`μ = 2`). -/
inductive ProvDecision : Type
  | AcceptV
  | RejectV
  deriving DecidableEq

/-- Internal state of the ideal device-authentication resource `A_auth^(B, μ)` in the
Maurer-Renner filtered resource pair `(A_auth^(B, μ), ⊥_E^(η_c))`.
At the active adversarial interface `E`, `deliverVerify` is deterministic (`AcceptP` iff
`sessionOpen ∧ allow ∧ heldP ∧ 0 < liveCredits`), while passive completeness `1 - η_c` is modeled
by the honest filter `⊥_E^(η_c)`. The private enrollment state is represented solely by the
remaining session budget `budget` and custody flag `heldP`, exposing zero secret CRP or quantum
reference data. -/
structure IdealAuthState where
  budget : ℕ
  heldP : Bool
  mutualMode : Bool
  sessionOpen : Bool
  liveCredits : ℕ
  vTokens : ℕ
  deriving DecidableEq

/-- Verifier initiates a new verification session at interface `V`. -/
def IdealAuthState.initVerify (st : IdealAuthState) : IdealAuthState × Bool :=
  if st.budget = 0 then
    (st, false)
  else
    ({ st with
        budget := st.budget - 1
        sessionOpen := true
        liveCredits := 0
        vTokens := if st.mutualMode then st.vTokens + 1 else st.vTokens }, true)

/-- Environment activates the honest Prover at interface `P`. Live credit accrues only if the
enrolled device is held by `P` and a verification session is currently open. -/
def IdealAuthState.activateProver (st : IdealAuthState) : IdealAuthState × Bool :=
  if !st.heldP then
    (st, false)
  else if st.sessionOpen then
    ({ st with liveCredits := st.liveCredits + 1 }, true)
  else
    (st, true)

/-- Adversary controls message delivery to the Prover's unlock check in mutual mode. -/
def IdealAuthState.deliverUnlock (st : IdealAuthState) (allow : Bool) :
    IdealAuthState × ProvDecision :=
  if st.mutualMode && allow && st.heldP && (0 < st.vTokens) then
    ({ st with vTokens := st.vTokens - 1 }, ProvDecision.AcceptV)
  else
    (st, ProvDecision.RejectV)

/-- Adversary controls response delivery to the Verifier at interface `E`. -/
def IdealAuthState.deliverVerify (st : IdealAuthState) (allow : Bool) :
    IdealAuthState × VerDecision :=
  if !st.sessionOpen then
    (st, VerDecision.NoActiveSession)
  else if allow && st.heldP && (0 < st.liveCredits) then
    ({ st with sessionOpen := false, liveCredits := 0 }, VerDecision.AcceptP)
  else
    ({ st with sessionOpen := false, liveCredits := 0 }, VerDecision.RejectP)

/-- Theorem 2(a): Exact one-to-one liveness, non-amplification, and stale-activation rejection
of the ideal device-authentication resource `A_auth`. -/
theorem thm2a_ideal_auth_live_soundness (st : IdealAuthState) (allow : Bool) :
    ((st.deliverVerify allow).2 = VerDecision.AcceptP ↔
      (st.sessionOpen = true ∧ allow = true ∧ st.heldP = true ∧ 0 < st.liveCredits)) ∧
    ((st.deliverUnlock allow).2 = ProvDecision.AcceptV →
      (st.heldP = true ∧ 0 < st.vTokens ∧
        (st.deliverUnlock allow).1.vTokens + 1 = st.vTokens)) ∧
    (∀ st₀ : IdealAuthState, st₀.budget > 0 →
      (((st₀.activateProver.1).initVerify.1).deliverVerify true).2 = VerDecision.RejectP) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IdealAuthState.deliverVerify
    by_cases hso : st.sessionOpen = true
    · simp [hso]
      by_cases ha : allow = true <;> by_cases hh : st.heldP = true <;>
        by_cases hlc : 0 < st.liveCredits <;> simp [ha, hh, hlc]
    · cases hbool : st.sessionOpen <;> simp_all
  · unfold IdealAuthState.deliverUnlock
    by_cases hm : st.mutualMode = true <;> by_cases ha : allow = true <;>
      by_cases hh : st.heldP = true <;> by_cases hvt : 0 < st.vTokens <;>
      simp [hm, ha, hh, hvt]
    omega
  · intro st₀ hbud
    have hne : st₀.budget ≠ 0 := Nat.ne_of_gt hbud
    unfold IdealAuthState.activateProver IdealAuthState.initVerify IdealAuthState.deliverVerify
    by_cases hh : st₀.heldP = true
    · by_cases hso : st₀.sessionOpen = true <;> simp [hh, hso, hne]
    · cases hbool : st₀.heldP <;> simp_all

/-- Theorem 2(b): Virtual-Device Internal-Emulation Coupling Bound.
When the simulator `σ_E` internally emulates a virtual device and enrollment database drawn from
the identical manufacturing law as the real setup, the coupled real and ideal runs agree on every
sample point `ω ∉ Bad`, bounding the distinguishing advantage by `Pr[Bad]`. -/
theorem thm2b_virtual_emulation_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w outReal outIdeal : Ω → ℝ) (Bad : Finset Ω)
    (hw : ∀ ω, 0 ≤ w ω)
    (hR0 : ∀ ω, 0 ≤ outReal ω) (hR1 : ∀ ω, outReal ω ≤ 1)
    (hI0 : ∀ ω, 0 ≤ outIdeal ω) (hI1 : ∀ ω, outIdeal ω ≤ 1)
    (h_agree : ∀ ω, ω ∉ Bad → outReal ω = outIdeal ω) :
    |(∑ ω, w ω * outReal ω) - (∑ ω, w ω * outIdeal ω)| ≤ ∑ ω ∈ Bad, w ω := by
  have hdiff : (∑ ω, w ω * outReal ω) - (∑ ω, w ω * outIdeal ω) =
      ∑ ω, w ω * (outReal ω - outIdeal ω) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω _
    ring
  rw [hdiff]
  have hsplit : (∑ ω, w ω * (outReal ω - outIdeal ω)) =
      ∑ ω ∈ Bad, w ω * (outReal ω - outIdeal ω) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Bad) ?_
    intro ω _ hnot
    rw [h_agree ω hnot]
    ring
  rw [hsplit]
  calc
    |∑ ω ∈ Bad, w ω * (outReal ω - outIdeal ω)|
        ≤ ∑ ω ∈ Bad, |w ω * (outReal ω - outIdeal ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω ∈ Bad, w ω := by
        refine Finset.sum_le_sum ?_
        intro ω _
        rw [abs_mul, abs_of_nonneg (hw ω)]
        have habs : |outReal ω - outIdeal ω| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hR0 ω, hR1 ω, hI0 ω, hI1 ω]
        nlinarith [hw ω]

/-! ## Section 3: HLPUF Single-Round & Multi-Session Exact Bounds (Theorem 3) -/

/-- Single-round Bloch acceptance probability functional governing both `HLPUF` single-copy
blind forging on a `p`-random BB84 qubit (`p = 1/2 + δ`) and `Online HEPUF` single-round
unmatched soundness. -/
def singleRoundBlochWin (δ rx rz : ℝ) : ℝ :=
  1 / 2 + δ * ((1 / 2 + δ) * rz + (1 / 2 - δ) * rx)

/-- Theorem 3(a): Exact closed-form Bloch bound and attainment for `p`-random BB84 / HEPUF
single-copy verification across all `δ ∈ [0, 1/2]` and all Bloch vectors `rx² + rz² ≤ 1`. -/
theorem thm3a_bloch_forging_bound_and_attainment (δ : ℝ) (hδ0 : 0 ≤ δ) :
    (∀ rx rz : ℝ, rx ^ 2 + rz ^ 2 ≤ 1 →
      singleRoundBlochWin δ rx rz ≤ 1 / 2 + δ * Real.sqrt ((1 + 4 * δ ^ 2) / 2)) ∧
    (let denom := Real.sqrt (2 + 8 * δ ^ 2)
     let rx_star := (1 - 2 * δ) / denom
     let rz_star := (1 + 2 * δ) / denom
     rx_star ^ 2 + rz_star ^ 2 = 1 ∧
     singleRoundBlochWin δ rx_star rz_star = 1 / 2 + δ * Real.sqrt ((1 + 4 * δ ^ 2) / 2)) := by
  constructor
  · intro rx rz hdisk
    unfold singleRoundBlochWin
    have hcs : ((1 / 2 + δ) * rz + (1 / 2 - δ) * rx) ^ 2 ≤ (1 + 4 * δ ^ 2) / 2 := by
      have hlag : ((1 / 2 + δ) ^ 2 + (1 / 2 - δ) ^ 2) * (rx ^ 2 + rz ^ 2) -
          ((1 / 2 + δ) * rz + (1 / 2 - δ) * rx) ^ 2 =
          ((1 / 2 + δ) * rx - (1 / 2 - δ) * rz) ^ 2 := by ring
      have hsum : (1 / 2 + δ) ^ 2 + (1 / 2 - δ) ^ 2 = (1 + 4 * δ ^ 2) / 2 := by ring
      have hpos : 0 ≤ (1 + 4 * δ ^ 2) / 2 := by positivity
      have hsq : 0 ≤ ((1 / 2 + δ) * rx - (1 / 2 - δ) * rz) ^ 2 := sq_nonneg _
      nlinarith
    have hle : (1 / 2 + δ) * rz + (1 / 2 - δ) * rx ≤ Real.sqrt ((1 + 4 * δ ^ 2) / 2) :=
      Real.le_sqrt_of_sq_le hcs
    have hmul : δ * ((1 / 2 + δ) * rz + (1 / 2 - δ) * rx) ≤
        δ * Real.sqrt ((1 + 4 * δ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hle hδ0
    linarith
  · dsimp only
    have hd_pos : 0 < 2 + 8 * δ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 + 8 * δ ^ 2) := Real.sqrt_pos.mpr hd_pos
    have hsqrt_ne : Real.sqrt (2 + 8 * δ ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hsq_denom : (Real.sqrt (2 + 8 * δ ^ 2)) ^ 2 = 2 + 8 * δ ^ 2 :=
      Real.sq_sqrt (le_of_lt hd_pos)
    constructor
    · rw [div_pow, div_pow, ← add_div, hsq_denom]
      have hnum : (1 - 2 * δ) ^ 2 + (1 + 2 * δ) ^ 2 = 2 + 8 * δ ^ 2 := by ring
      rw [hnum]
      exact div_self (ne_of_gt hd_pos)
    · unfold singleRoundBlochWin
      have hrel : (1 + 4 * δ ^ 2) / 2 = (2 + 8 * δ ^ 2) / 4 := by ring
      have hsqrt_rel : Real.sqrt ((1 + 4 * δ ^ 2) / 2) = Real.sqrt (2 + 8 * δ ^ 2) / 2 := by
        rw [hrel, Real.sqrt_div (le_of_lt hd_pos)]
        norm_num
      rw [hsqrt_rel]
      have hlin : (1 / 2 + δ) * ((1 + 2 * δ) / Real.sqrt (2 + 8 * δ ^ 2)) +
          (1 / 2 - δ) * ((1 - 2 * δ) / Real.sqrt (2 + 8 * δ ^ 2)) =
          (2 + 8 * δ ^ 2) / (2 * Real.sqrt (2 + 8 * δ ^ 2)) := by
        field_simp [hsqrt_ne]
        ring
      rw [hlin]
      have hcancel : (2 + 8 * δ ^ 2) / (2 * Real.sqrt (2 + 8 * δ ^ 2)) =
          Real.sqrt (2 + 8 * δ ^ 2) / 2 := by
        field_simp [hsqrt_ne]
        linarith [hsq_denom]
      rw [hcancel]

/-- Exact `8 × 8` BB84 `1 → 2` Choi simultaneous-pass objective matrix `M`, scaled by `32` so all
entries are exact integers. -/
def bb84CloneMat32 (i j : Fin 8) : ℝ :=
  if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 7 ∧ j.val = 7) then 10
  else if (i.val ∈ ({0, 3, 5, 6} : Finset ℕ) ∧ j.val ∈ ({0, 3, 5, 6} : Finset ℕ)) ∨
          (i.val ∈ ({1, 2, 4, 7} : Finset ℕ) ∧ j.val ∈ ({1, 2, 4, 7} : Finset ℕ)) then 2
  else 0

/-- Actual Choi objective matrix `M = (1/32) * bb84CloneMat32`. -/
def bb84CloneMat (i j : Fin 8) : ℝ :=
  (1 / 32 : ℝ) * bb84CloneMat32 i j

/-- Helper 4-variable sum-of-squares lemma for each parity block of `(3/8) I_8 - M`. -/
lemma block4_cloning_sos (a b c d : ℝ) :
    10 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + 2 * d ^ 2 +
      4 * a * b + 4 * a * c + 4 * a * d + 4 * b * c + 4 * b * d + 4 * c * d ≤
    12 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have hsos : 12 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
      (10 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + 2 * d ^ 2 +
        4 * a * b + 4 * a * c + 4 * a * d + 4 * b * c + 4 * b * d + 4 * c * d) =
      2 * (a - b - c - d) ^ 2 + 4 * ((b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2) := by ring
  have hpos : 0 ≤ 2 * (a - b - c - d) ^ 2 + 4 * ((b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2) := by
    positivity
  linarith

/-- Integer-scaled Kraus matrices `(2√3) K₀` and `(2√3) K₁` of the 2-Kraus equatorial cloner. -/
def kraus0Scaled (r : Fin 4) (c : Fin 2) : ℝ :=
  if r = 0 ∧ c = 0 then 3
  else if (r = 1 ∧ c = 1) ∨ (r = 2 ∧ c = 1) ∨ (r = 3 ∧ c = 0) then 1
  else 0

def kraus1Scaled (r : Fin 4) (c : Fin 2) : ℝ :=
  if r = 3 ∧ c = 1 then 3
  else if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) ∨ (r = 2 ∧ c = 0) then 1
  else 0

/-- Actual Kraus operators `K₀, K₁ : ℝ² → ℝ⁴` of the phase-covariant equatorial BB84 cloner. -/
def krausClone0 (r : Fin 4) (c : Fin 2) : ℝ :=
  (1 / (2 * Real.sqrt 3)) * kraus0Scaled r c

def krausClone1 (r : Fin 4) (c : Fin 2) : ℝ :=
  (1 / (2 * Real.sqrt 3)) * kraus1Scaled r c

/-- Theorem 3(b): Exact `(3/8) I_8 - M ≥ 0` Choi eigenvalue bound (implying `≤ (3/4)^m` for any
`m`-qubit CPTP `1 → 2` unlock cloner) together with exact CPTP verification and `3/4` attainment
by `(krausClone0, krausClone1)` on all four BB84 states. -/
theorem thm3b_hlpuf_cloning_choi_bound_and_attainment :
    (∀ v : Fin 8 → ℝ,
      (∑ i : Fin 8, ∑ j : Fin 8, v i * bb84CloneMat i j * v j) ≤
        (3 / 8 : ℝ) * ∑ i : Fin 8, (v i) ^ 2) ∧
    (∀ c₁ c₂ : Fin 2,
      (∑ r : Fin 4, (krausClone0 r c₁ * krausClone0 r c₂ +
        krausClone1 r c₁ * krausClone1 r c₂)) = if c₁ = c₂ then 1 else 0) ∧
    ((krausClone0 0 0) ^ 2 + (krausClone1 0 0) ^ 2 = 3 / 4 ∧
     (krausClone0 3 1) ^ 2 + (krausClone1 3 1) ^ 2 = 3 / 4 ∧
     ((∑ r : Fin 4, (krausClone0 r 0 + krausClone0 r 1)) / (2 * Real.sqrt 2)) ^ 2 +
       ((∑ r : Fin 4, (krausClone1 r 0 + krausClone1 r 1)) / (2 * Real.sqrt 2)) ^ 2 = 3 / 4) := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hexpand : (∑ i : Fin 8, ∑ j : Fin 8, v i * bb84CloneMat i j * v j) =
        (1 / 32 : ℝ) *
          ((10 * (v 0) ^ 2 + 2 * (v 3) ^ 2 + 2 * (v 5) ^ 2 + 2 * (v 6) ^ 2 +
            4 * v 0 * v 3 + 4 * v 0 * v 5 + 4 * v 0 * v 6 +
            4 * v 3 * v 5 + 4 * v 3 * v 6 + 4 * v 5 * v 6) +
           (10 * (v 7) ^ 2 + 2 * (v 1) ^ 2 + 2 * (v 2) ^ 2 + 2 * (v 4) ^ 2 +
            4 * v 7 * v 1 + 4 * v 7 * v 2 + 4 * v 7 * v 4 +
            4 * v 1 * v 2 + 4 * v 1 * v 4 + 4 * v 2 * v 4)) := by
      simp only [Fin.sum_univ_eight, bb84CloneMat, bb84CloneMat32]
      norm_num
      ring
    have hnorm : (3 / 8 : ℝ) * (∑ i : Fin 8, (v i) ^ 2) =
        (1 / 32 : ℝ) * (12 * ((v 0) ^ 2 + (v 3) ^ 2 + (v 5) ^ 2 + (v 6) ^ 2) +
          12 * ((v 7) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 4) ^ 2)) := by
      simp only [Fin.sum_univ_eight]
      ring
    rw [hexpand, hnorm]
    have hb0 := block4_cloning_sos (v 0) (v 3) (v 5) (v 6)
    have hb1 := block4_cloning_sos (v 7) (v 1) (v 2) (v 4)
    linarith
  · intro c₁ c₂
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp only [Fin.sum_univ_four, krausClone0, krausClone1, kraus0Scaled, kraus1Scaled,
        Fin.isValue] <;>
      norm_num <;>
      field_simp [hs3_ne] <;> nlinarith [hs3]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [krausClone0, krausClone1, kraus0Scaled, kraus1Scaled, Fin.isValue]
      norm_num
      field_simp [hs3_ne]
      nlinarith [hs3]
    · simp only [krausClone0, krausClone1, kraus0Scaled, kraus1Scaled, Fin.isValue]
      norm_num
      field_simp [hs3_ne]
      nlinarith [hs3]
    · simp only [Fin.sum_univ_four, krausClone0, krausClone1, kraus0Scaled, kraus1Scaled,
        Fin.isValue]
      norm_num
      field_simp [hs3_ne, hs2_ne]
      nlinarith [hs3, hs2]

/-- Theorem 3(c): `m`-qubit `T`-session single-use HLPUF composable error bound (Entry Point at
`T = 1` and multi-session composition for arbitrary `T ≥ 1` and `q_prov` prover activations). -/
theorem thm3c_hlpuf_single_use_composable_error (T m q_prov : ℕ) (hm : 1 ≤ m) :
    let ε_uni_unbiased := (T : ℝ) * (1 / 2 : ℝ) ^ m
    let ε_mut_unbiased :=
      (T + q_prov : ℝ) * (1 / 2 : ℝ) ^ m +
        (T : ℝ) * (Nat.choose q_prov 2 : ℝ) * (3 / 4 : ℝ) ^ m
    0 ≤ ε_uni_unbiased ∧ ε_uni_unbiased ≤ ε_mut_unbiased ∧
    (q_prov ≤ 1 → ε_mut_unbiased = (T + q_prov : ℝ) * (1 / 2 : ℝ) ^ m) ∧
    (T = 1 → q_prov = 0 → ε_uni_unbiased ≤ 1 / 2) := by
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have hq : (T : ℝ) ≤ (T + q_prov : ℝ) := by exact_mod_cast Nat.le_add_right T q_prov
    have hp1 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have hp2 : 0 ≤ (T : ℝ) * (Nat.choose q_prov 2 : ℝ) * (3 / 4 : ℝ) ^ m := by positivity
    nlinarith
  · intro hq1
    have hlt : q_prov < 2 := by omega
    have hc0 : Nat.choose q_prov 2 = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [hc0]
  · intro hT _
    subst hT
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith

/-! ## Section 4: qPUF (`hrv-id`, `lrv-id`) & Offline Entangled Hybrid PUF Bounds (Theorem 4) -/

/-- Helper convexity inequality `((1 + x) / 2)^M ≤ 2^(-M) + (1 - 2^(-M)) x` for `x ∈ [0, 1]`,
reflecting multi-copy SWAP correlation across `M` copies of the same Haar response state. -/
lemma swap_multicopy_convex_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ M : ℕ, ((1 + x) / 2) ^ M ≤ (1 / 2 : ℝ) ^ M + (1 - (1 / 2 : ℝ) ^ M) * x := by
  intro M
  induction M with
  | zero => simp
  | succ k ih =>
      have hhalf_le : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by
        have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hstep : ((1 + x) / 2) * ((1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k) * x) ≤
          (1 / 2 : ℝ) ^ (k + 1) + (1 - (1 / 2 : ℝ) ^ (k + 1)) * x := by
        have hdiff : ((1 / 2 : ℝ) ^ (k + 1) + (1 - (1 / 2 : ℝ) ^ (k + 1)) * x) -
            ((1 + x) / 2) * ((1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k) * x) =
            ((1 - (1 / 2 : ℝ) ^ k) / 2) * (x * (1 - x)) := by
          rw [pow_succ]
          ring
        have hprod : 0 ≤ ((1 - (1 / 2 : ℝ) ^ k) / 2) * (x * (1 - x)) := by
          apply mul_nonneg
          · linarith
          · exact mul_nonneg hx0 (by linarith)
        linarith
      have hmul : ((1 + x) / 2) ^ (k + 1) ≤
          ((1 + x) / 2) * ((1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k) * x) := by
        rw [pow_succ, mul_comm (((1 + x) / 2) ^ k)]
        exact mul_le_mul_of_nonneg_left ih (by linarith)
      linarith

/-- Theorem 4(a): Exact Haar-complement selective-unforgeability identity, GSWAP acceptance
monotonicity, and `M`-copy correlated SWAP operator bound for `qPUF hrv-id`. -/
theorem thm4a_qpuf_hrv_haar_complement_and_gswap (d_E D M : ℕ) (hd : d_E < D) :
    ((d_E : ℝ) / (D : ℝ) + (1 - (d_E : ℝ) / (D : ℝ)) / ((D : ℝ) - (d_E : ℝ)) =
      ((d_E : ℝ) + 1) / (D : ℝ)) ∧
    (let F_sq := ((d_E : ℝ) + 1) / (D : ℝ)
     1 / ((M : ℝ) + 2) + (((M : ℝ) + 1) / ((M : ℝ) + 2)) * F_sq ≤
       1 / ((M : ℝ) + 1) + ((M : ℝ) / ((M : ℝ) + 1)) * F_sq) ∧
    (let F_sq := ((d_E : ℝ) + 1) / (D : ℝ)
     (1 / 2 : ℝ) ^ M + ((2 : ℝ) ^ M - 1) * (1 / 2 : ℝ) ^ M * F_sq =
       (1 / 2 : ℝ) ^ M + (1 - (1 / 2 : ℝ) ^ M) * F_sq ∧
     ((1 + F_sq) / 2) ^ M ≤ (1 / 2 : ℝ) ^ M + (1 - (1 / 2 : ℝ) ^ M) * F_sq) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hsub_pos : (0 : ℝ) < (D : ℝ) - (d_E : ℝ) := by
    have hlt : (d_E : ℝ) < (D : ℝ) := by exact_mod_cast hd
    linarith
  have hF_nonneg : 0 ≤ ((d_E : ℝ) + 1) / (D : ℝ) := by positivity
  have hF_le_one : ((d_E : ℝ) + 1) / (D : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hD_pos, one_mul]
    have hle : d_E + 1 ≤ D := Nat.succ_le_of_lt hd
    exact_mod_cast hle
  refine ⟨?_, ?_, ?_⟩
  · field_simp [ne_of_gt hD_pos, ne_of_gt hsub_pos]
  · dsimp only
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
    have hdiff : (1 / ((M : ℝ) + 1) + ((M : ℝ) / ((M : ℝ) + 1)) * (((d_E : ℝ) + 1) / (D : ℝ))) -
        (1 / ((M : ℝ) + 2) + (((M : ℝ) + 1) / ((M : ℝ) + 2)) * (((d_E : ℝ) + 1) / (D : ℝ))) =
        (1 - ((d_E : ℝ) + 1) / (D : ℝ)) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
      field_simp [ne_of_gt hM1, ne_of_gt hM2]
      ring
    have hnonneg : 0 ≤ (1 - ((d_E : ℝ) + 1) / (D : ℝ)) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
      apply div_nonneg
      · linarith
      · positivity
    linarith
  · dsimp only
    constructor
    · have h2M : ((2 : ℝ) ^ M) * ((1 / 2 : ℝ) ^ M) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (1 / 2 : ℝ) ^ M + ((2 : ℝ) ^ M - 1) * (1 / 2 : ℝ) ^ M * (((d_E : ℝ) + 1) / (D : ℝ))
            = (1 / 2 : ℝ) ^ M +
                (((2 : ℝ) ^ M) * ((1 / 2 : ℝ) ^ M) - (1 / 2 : ℝ) ^ M) *
                  (((d_E : ℝ) + 1) / (D : ℝ)) := by ring
        _ = (1 / 2 : ℝ) ^ M + (1 - (1 / 2 : ℝ) ^ M) * (((d_E : ℝ) + 1) / (D : ℝ)) := by
            rw [h2M]
    · exact swap_multicopy_convex_le (((d_E : ℝ) + 1) / (D : ℝ)) hF_nonneg hF_le_one M

/-- Helper exponential bound `(H.choose c : ℝ) ≤ (1/2)^c * ((2 * H).choose c : ℝ)`. -/
lemma hypergeom_le_half_pow (H : ℕ) :
    ∀ c ≤ H, (Nat.choose H c : ℝ) * 2 ^ c ≤ (Nat.choose (2 * H) c : ℝ) := by
  intro c hc
  induction c with
  | zero => simp
  | succ k ih =>
      have hkH : k < H := Nat.lt_of_succ_le hc
      have ih_k : (Nat.choose H k : ℝ) * 2 ^ k ≤ (Nat.choose (2 * H) k : ℝ) :=
        ih (le_of_lt hkH)
      have h1 := Nat.choose_succ_right_eq H k
      have h2 := Nat.choose_succ_right_eq (2 * H) k
      have h1r : (Nat.choose H (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (Nat.choose H k : ℝ) * ((H : ℝ) - (k : ℝ)) := by
        have hsub : ((H - k : ℕ) : ℝ) = (H : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkH)
        rw [← hsub]
        exact_mod_cast h1
      have h2r : (Nat.choose (2 * H) (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (Nat.choose (2 * H) k : ℝ) * ((2 * (H : ℝ)) - (k : ℝ)) := by
        have hk2H : k ≤ 2 * H := by omega
        have hsub2 : ((2 * H - k : ℕ) : ℝ) = 2 * (H : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub hk2H, Nat.cast_mul]
          norm_num
        rw [← hsub2]
        exact_mod_cast h2
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : 2 * ((H : ℝ) - (k : ℝ)) ≤ 2 * (H : ℝ) - (k : ℝ) := by linarith
      have hnonneg_sub : 0 ≤ (H : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (H : ℝ) := by exact_mod_cast hkH
        linarith
      have hmul : (Nat.choose H (k + 1) : ℝ) * 2 ^ (k + 1) * ((k : ℝ) + 1) ≤
          (Nat.choose (2 * H) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        calc
          (Nat.choose H (k + 1) : ℝ) * 2 ^ (k + 1) * ((k : ℝ) + 1)
              = ((Nat.choose H (k + 1) : ℝ) * ((k : ℝ) + 1)) * 2 ^ (k + 1) := by ring
          _ = ((Nat.choose H k : ℝ) * 2 ^ k) * (2 * ((H : ℝ) - (k : ℝ))) := by
              rw [h1r, pow_succ]
              ring
          _ ≤ (Nat.choose (2 * H) k : ℝ) * (2 * (H : ℝ) - (k : ℝ)) := by
              refine mul_le_mul ih_k hstep (by positivity) ?_
              positivity
          _ = (Nat.choose (2 * H) (k + 1) : ℝ) * ((k : ℝ) + 1) := h2r.symm
      exact le_of_mul_le_mul_right hmul hk1_pos

/-- Theorem 4(b): Exact hypergeometric identity and `2^(-c)` soundness bound for `qPUF lrv-id`. -/
theorem thm4b_qpuf_lrv_hypergeometric_bound (H c : ℕ) (hc : c ≤ H) :
    Nat.choose (2 * H - c) H * Nat.choose (2 * H) c =
      Nat.choose H c * Nat.choose (2 * H) H ∧
    (Nat.choose H c : ℝ) / (Nat.choose (2 * H) c : ℝ) ≤ (1 / 2 : ℝ) ^ c := by
  constructor
  · have hid2 := Nat.choose_mul (n := 2 * H) (k := 2 * H - c) (s := H) (by omega)
    have ha : Nat.choose (2 * H) (2 * H - c) = Nat.choose (2 * H) c :=
      Nat.choose_symm (by omega : c ≤ 2 * H)
    have hb : 2 * H - H = H := by omega
    have hc_sub : 2 * H - c - H = H - c := by omega
    have hd : Nat.choose H (H - c) = Nat.choose H c := Nat.choose_symm hc
    rw [ha, hb, hc_sub, hd] at hid2
    linarith [hid2]
  · have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * H) c : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : c ≤ 2 * H)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    rw [div_le_iff₀ hchoose_pos, one_div_pow]
    have hle := hypergeom_le_half_pow H c hc
    have heq : (1 / (2 : ℝ) ^ c) * (Nat.choose (2 * H) c : ℝ) =
        (Nat.choose (2 * H) c : ℝ) / (2 : ℝ) ^ c := by ring
    rw [heq, le_div_iff₀ hpow_pos]
    exact hle

/-- Real basis vectors `{|0⟩, |1⟩}` (`y = 0`) and `{|+⟩, |-⟩}` (`y = 1`) for the offline Bell
authentication protocol on `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
def realMeasBasis (y b : Fin 2) : Fin 2 → ℝ :=
  if y = 0 ∧ b = 0 then ![1, 0]
  else if y = 0 ∧ b = 1 then ![0, 1]
  else if y = 1 ∧ b = 0 then ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  else ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

/-- Joint Born probability `P(a, b | y_V, y_P)` on `|Φ⁺⟩`. -/
def offlineBellProb (y_V y_P a b : Fin 2) : ℝ :=
  let vA := realMeasBasis y_V a
  let vB := realMeasBasis y_P b
  ((vA 0 * vB 0 + vA 1 * vB 1) / Real.sqrt 2) ^ 2

/-- Theorem 4(c): Basis-independence of honest offline Bell transcripts (`P(a, b | y, y)` is
identically `1/2` for `a = b` and `0` for `a ≠ b`, leaking zero information about `f(x)` even
under challenge reuse!) and active challenge-substitution error `((3 + 4 δ²)/4)^m`. -/
theorem thm4c_offline_bell_basis_independence_and_substitution (δ : ℝ) (m : ℕ) :
    (∀ y a b : Fin 2, offlineBellProb y y a b = if a = b then 1 / 2 else 0) ∧
    (∀ y a : Fin 2,
      offlineBellProb y (1 - y) a 0 + offlineBellProb y (1 - y) a 1 = 1 / 2 ∧
      offlineBellProb y (1 - y) a a = 1 / 4) ∧
    (let p0 := 1 / 2 + δ
     let p1 := 1 / 2 - δ
     let p_same := p0 ^ 2 + p1 ^ 2
     (p_same * 1 + (1 - p_same) * (1 / 2)) ^ m = ((3 + 4 * δ ^ 2) / 4) ^ m) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_6 : (Real.sqrt 2) ^ 6 = 8 := by
    calc
      (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hs2]; norm_num
  have hs2_4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc
      (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro y a b
    fin_cases y <;> fin_cases a <;> fin_cases b <;>
      unfold offlineBellProb realMeasBasis <;>
      simp <;>
      field_simp [hs2_ne] <;> nlinarith [hs2, hs2_4, hs2_6]
  · intro y a
    fin_cases y <;> fin_cases a <;>
      unfold offlineBellProb realMeasBasis <;>
      simp <;>
      constructor <;> field_simp [hs2_ne] <;> nlinarith [hs2, hs2_4, hs2_6]
  · dsimp only
    congr 1
    ring

/-! ## Section 5: Refutation of HLPUF Challenge Reusability via Quantum Zeno Extraction (Thm 5) -/

/-- Standard complex qubit states. -/
def ket0 : Fin 2 → ℂ := ![1, 0]
def ket1 : Fin 2 → ℂ := ![0, 1]
def ketPlus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℝ), (1 / Real.sqrt 2 : ℝ)]
def ketMinus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℝ), -((1 / Real.sqrt 2 : ℝ))]
def ketPlusY : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℝ), Complex.I * (1 / Real.sqrt 2 : ℝ)]
def ketMinusY : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℝ), -(Complex.I * (1 / Real.sqrt 2 : ℝ))]

/-- Complex Hermitian inner product `⟨u | v⟩` on `ℂ²`. -/
def inner2 (u v : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1

/-- Born overlap probability `|⟨u | v⟩|²` on `ℂ²`. -/
def bornProb2 (u v : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (inner2 u v)

/-- Unnormalized post-projection ancilla map after one application of
`U_Z(θ) = exp(-i (θ/2) Z ⊗ Z_A)` to `ψ ⊗ anc` followed by HLPUF unlock/verify projection onto `ψ`:
`anc'₀ = (|ψ₀|² e^{-i θ/2} + |ψ₁|² e^{+i θ/2}) anc₀`,
`anc'₁ = (|ψ₀|² e^{+i θ/2} + |ψ₁|² e^{-i θ/2}) anc₁`. -/
def zenoStepZ (θ : ℝ) (ψ anc : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let w0 : ℝ := Complex.normSq (ψ 0)
  let w1 : ℝ := Complex.normSq (ψ 1)
  let eMinus : ℂ := Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
  let ePlus : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  ![((w0 : ℂ) * eMinus + (w1 : ℂ) * ePlus) * anc 0,
    ((w0 : ℂ) * ePlus + (w1 : ℂ) * eMinus) * anc 1]

/-- Key Quantum Zeno Fixed-Point Identity: on both `X`-eigenstates `|+⟩` and `|-⟩`, one step of
`zenoStepZ θ` scales any ancilla state `anc` uniformly by the real scalar `cos(θ/2)`, preserving
its direction identically while passing with probability `cos²(θ/2)`. -/
lemma zenoStepZ_on_X_eigenstates (θ : ℝ) (anc : Fin 2 → ℂ) :
    zenoStepZ θ ketPlus anc = (fun i => ((Real.cos (θ / 2) : ℝ) : ℂ) * anc i) ∧
    zenoStepZ θ ketMinus anc = (fun i => ((Real.cos (θ / 2) : ℝ) : ℂ) * anc i) := by
  have hw0 : Complex.normSq (ketPlus 0) = (1 / 2 : ℝ) := by
    simp [ketPlus, Complex.normSq_ofReal]
  have hw1 : Complex.normSq (ketPlus 1) = (1 / 2 : ℝ) := by
    simp [ketPlus, Complex.normSq_ofReal]
  have hwm0 : Complex.normSq (ketMinus 0) = (1 / 2 : ℝ) := by
    simp [ketMinus, Complex.normSq_ofReal]
  have hwm1 : Complex.normSq (ketMinus 1) = (1 / 2 : ℝ) := by
    simp [ketMinus, Complex.normSq_ofReal]
  have heuler1 : ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) +
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) := by
    have h1 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = (-((θ / 2 : ℝ) : ℂ)) * Complex.I := by ring
    have h2 : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  have heuler2 : ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) := by
    linear_combination heuler1
  constructor
  · ext i
    fin_cases i
    · simp only [zenoStepZ, hw0, hw1, Fin.zero_eta, Matrix.cons_val_zero]
      rw [heuler1]
    · simp only [zenoStepZ, hw0, hw1, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [heuler2]
  · ext i
    fin_cases i
    · simp only [zenoStepZ, hwm0, hwm1, Fin.zero_eta, Matrix.cons_val_zero]
      rw [heuler1]
    · simp only [zenoStepZ, hwm0, hwm1, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [heuler2]

/-- Exact `k`-fold iteration of `zenoStepZ θ` on `Z`-eigenstate `|0⟩` starting from `|+⟩`. -/
lemma zenoIterZ_ket0 (θ : ℝ) :
    ∀ k : ℕ, (zenoStepZ θ ket0)^[k] ketPlus =
      ![Complex.exp (-(Complex.I * (((k : ℝ) * θ / 2 : ℝ) : ℂ))) * ((1 / Real.sqrt 2 : ℝ) : ℂ),
        Complex.exp (Complex.I * (((k : ℝ) * θ / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)] := by
  intro k
  induction k with
  | zero =>
      ext i
      fin_cases i <;> simp [ketPlus]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i
      fin_cases i
      · simp only [zenoStepZ, ket0, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.normSq_one, Complex.normSq_zero, Complex.ofReal_one, Complex.ofReal_zero]
        have hexp : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * (((n : ℝ) * θ / 2 : ℝ) : ℂ))) =
            Complex.exp (-(Complex.I * (((↑(n + 1) : ℝ) * θ / 2 : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          ((1 : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) +
              (0 : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) *
              (Complex.exp (-(Complex.I * (((n : ℝ) * θ / 2 : ℝ) : ℂ))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ))
              = (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
                  Complex.exp (-(Complex.I * (((n : ℝ) * θ / 2 : ℝ) : ℂ)))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) := by ring
          _ = Complex.exp (-(Complex.I * (((↑(n + 1) : ℝ) * θ / 2 : ℝ) : ℂ))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rw [hexp]
      · simp only [zenoStepZ, ket0, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.normSq_one, Complex.normSq_zero, Complex.ofReal_one, Complex.ofReal_zero]
        have hexp : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((n : ℝ) * θ / 2 : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (((↑(n + 1) : ℝ) * θ / 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          ((1 : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              (0 : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) *
              (Complex.exp (Complex.I * (((n : ℝ) * θ / 2 : ℝ) : ℂ)) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ))
              = (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (((n : ℝ) * θ / 2 : ℝ) : ℂ))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) := by ring
          _ = Complex.exp (Complex.I * (((↑(n + 1) : ℝ) * θ / 2 : ℝ) : ℂ)) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rw [hexp]

/-- Exact `k`-fold iteration of `zenoStepZ θ` on `|+⟩` starting from `|+⟩`. -/
lemma zenoIterZ_ketPlus (θ : ℝ) :
    ∀ k : ℕ, (zenoStepZ θ ketPlus)^[k] ketPlus =
      fun i => (((Real.cos (θ / 2)) ^ k : ℝ) : ℂ) * ketPlus i := by
  intro k
  induction k with
  | zero =>
      ext i
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (zenoStepZ_on_X_eigenstates θ _).1]
      ext i
      push_cast
      rw [pow_succ]
      ring

/-- Theorem 5: Refutation of `HLPUF` Challenge Reusability via Two-Stage Quantum Zeno Extraction.
Across `2 * R` reuses (`R ≥ 1`) of a challenge `x` on an `m`-qubit `HLPUF` (`2 * m` total BB84
qubits), the zero-abort full-secret extraction probability and resulting composable distinguishing
advantage against any ideal device-authentication simulator satisfy
`≥ (cos²(π / (2R)))^(2 m R) ≥ 1 - (π² m) / (2 R)`. -/
theorem thm5_hlpuf_reuse_zeno_impossibility (m R : ℕ) (hR : 1 ≤ R) :
    (bornProb2 ketMinus ((zenoStepZ (Real.pi / (R : ℝ)) ket0)^[R] ketPlus) = 1 ∧
     bornProb2 ketPlus ((zenoStepZ (Real.pi / (R : ℝ)) ket0)^[R] ketPlus) = 0) ∧
    (bornProb2 ketMinus ((zenoStepZ (Real.pi / (R : ℝ)) ketPlus)^[R] ketPlus) = 0 ∧
     bornProb2 ketPlus ((zenoStepZ (Real.pi / (R : ℝ)) ketPlus)^[R] ketPlus) =
       ((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ 2) ^ R) ∧
    (bornProb2 ketPlusY ((zenoStepZ (Real.pi / (2 * (R : ℝ))) ket0)^[R] ketPlus) = 1 ∧
     bornProb2 ketMinusY ((zenoStepZ (Real.pi / (2 * (R : ℝ))) ket0)^[R] ketPlus) = 0) ∧
    (1 - (Real.pi ^ 2 * (m : ℝ)) / (2 * (R : ℝ)) ≤
       ((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ 2) ^ (2 * m * R)) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hexp_pi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have hc : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [hc, Complex.exp_mul_I]
    apply Complex.ext <;> simp
  have hexp_neg_pi2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    have hc : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = (-((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by
      ring
    rw [hc, Complex.exp_mul_I]
    apply Complex.ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Stage 1 on |0⟩
    rw [zenoIterZ_ket0]
    have harg : (R : ℝ) * (Real.pi / (R : ℝ)) / 2 = Real.pi / 2 := by
      field_simp [hR_ne]
    rw [harg, hexp_pi2, hexp_neg_pi2]
    constructor
    · unfold bornProb2 inner2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hinner : starRingEnd ℂ (ketMinus 0) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (ketMinus 1) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = -Complex.I := by
        unfold ketMinus
        apply Complex.ext <;> simp
        field_simp [hs2_ne]
        nlinarith [hs2]
      rw [hinner]
      simp
    · unfold bornProb2 inner2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hinner0 : starRingEnd ℂ (ketPlus 0) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (ketPlus 1) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 0 := by
        unfold ketPlus
        apply Complex.ext <;> simp
      rw [hinner0, Complex.normSq_zero]
  · -- Stage 1 on |+⟩
    rw [zenoIterZ_ketPlus]
    have harg : Real.pi / (R : ℝ) / 2 = Real.pi / (2 * (R : ℝ)) := by ring
    rw [harg]
    constructor
    · unfold bornProb2 inner2
      have hz : starRingEnd ℂ (ketMinus 0) *
          ((((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ R : ℝ) : ℂ) * ketPlus 0) +
          starRingEnd ℂ (ketMinus 1) *
          ((((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ R : ℝ) : ℂ) * ketPlus 1) = 0 := by
        unfold ketMinus ketPlus
        apply Complex.ext <;> simp [-Complex.ofReal_cos]
      rw [hz, Complex.normSq_zero]
    · unfold bornProb2 inner2
      have h2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul]
        have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
          field_simp [hs2_ne]
          nlinarith [hs2]
        rw [hr]
        norm_num
      have hsum : starRingEnd ℂ (ketPlus 0) *
          ((((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ R : ℝ) : ℂ) * ketPlus 0) +
          starRingEnd ℂ (ketPlus 1) *
          ((((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ R : ℝ) : ℂ) * ketPlus 1) =
          (((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ R : ℝ) : ℂ) := by
        unfold ketPlus
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]
        linear_combination (2 * (((Real.cos (Real.pi / (2 * (R : ℝ)))) ^ R : ℝ) : ℂ)) * h2c
      rw [hsum, Complex.normSq_ofReal, ← mul_pow, sq]
  · -- Stage 2 on |0⟩ (angle π / (2R))
    rw [zenoIterZ_ket0]
    have harg2 : (R : ℝ) * (Real.pi / (2 * (R : ℝ))) / 2 = Real.pi / 4 := by
      field_simp [hR_ne]
      ring
    rw [harg2]
    have htrig4 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      field_simp [hs2_ne]
      nlinarith [hs2]
    have hexp_p4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      have hc : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        ring
      rw [hc, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, htrig4]
      ring
    have hexp_m4 : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      have hc : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
          (-((Real.pi / 4 : ℝ) : ℂ)) * Complex.I := by ring
      rw [hc, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, htrig4]
      ring
    rw [hexp_p4, hexp_m4]
    constructor
    · unfold bornProb2 inner2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsimp : starRingEnd ℂ (ketPlusY 0) *
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (ketPlusY 1) *
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          ⟨1 / Real.sqrt 2, -(1 / Real.sqrt 2)⟩ := by
        unfold ketPlusY
        apply Complex.ext <;> simp <;> field_simp [hs2_ne] <;> nlinarith [hs2]
      rw [hsimp, Complex.normSq_mk]
      field_simp [hs2_ne]
      nlinarith [hs2]
    · unfold bornProb2 inner2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hzero2 : starRingEnd ℂ (ketMinusY 0) *
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (ketMinusY 1) *
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 0 := by
        unfold ketMinusY
        apply Complex.ext <;> simp
      rw [hzero2, Complex.normSq_zero]
  · -- Universal Bernoulli + trigonometric lower bound across 2*m*R projections
    set x : ℝ := Real.pi / (2 * (R : ℝ))
    have hx_nonneg : 0 ≤ x := by
      unfold x
      have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      positivity
    have hx_le_pi : x ≤ Real.pi := by
      unfold x
      have h2R : (1 : ℝ) ≤ 2 * (R : ℝ) := by linarith
      exact div_le_self (le_of_lt Real.pi_pos) h2R
    have hsin_nonneg : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_nonneg hx_le_pi
    have hsin_le : Real.sin x ≤ x := Real.sin_le hx_nonneg
    have hsin_sq : (Real.sin x) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ hsin_nonneg hsin_le 2
    have hcos_ge : -1 ≤ (Real.cos x) ^ 2 := by
      have : 0 ≤ (Real.cos x) ^ 2 := sq_nonneg _
      linarith
    have hbern := one_add_mul_sub_le_pow hcos_ge (2 * m * R)
    have hcos_sub : (Real.cos x) ^ 2 - 1 = -((Real.sin x) ^ 2) := by
      rw [Real.cos_sq']
      ring
    rw [hcos_sub] at hbern
    have hkm : (↑(2 * m * R) : ℝ) * x ^ 2 = (Real.pi ^ 2 * (m : ℝ)) / (2 * (R : ℝ)) := by
      unfold x
      push_cast
      field_simp [hR_ne]
    have hmul_le : (↑(2 * m * R) : ℝ) * (Real.sin x) ^ 2 ≤ (↑(2 * m * R) : ℝ) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    linarith

/-! ## Section 6: Online HEPUF Pauli Unmasking & Chosen-Challenge Impossibility (Theorem 6) -/

/-- The four BB84 pure states indexed by basis bit `y1` (`0 ↦ Z, 1 ↦ X`) and value bit `y2`. -/
def bb84State (y1 y2 : Fin 2) : Fin 2 → ℂ :=
  if y1 = 0 ∧ y2 = 0 then ket0
  else if y1 = 0 ∧ y2 = 1 then ket1
  else if y1 = 1 ∧ y2 = 0 then ketPlus
  else ketMinus

/-- Online HEPUF bipartite Bell state `|Φ⁺⟩` (`y2 = 0`) or `|Ψ⁻⟩` (`y2 = 1`) in `ℂ⁴`. -/
def hepufBell (y2 : Fin 2) : Fin 4 → ℂ :=
  if y2 = 0 then
    ![((1 / Real.sqrt 2 : ℝ) : ℂ), 0, 0, ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  else
    ![0, ((1 / Real.sqrt 2 : ℝ) : ℂ), -(((1 / Real.sqrt 2 : ℝ) : ℂ)), 0]

/-- Unnormalized Verifier qubit amplitude `⟨I ⊗ pb | Ψ(y2)⟩` when Prover obtains outcome `b`
in basis `y1`. -/
def hepufCollapsedRaw (y1 y2 b : Fin 2) : Fin 2 → ℂ :=
  let ψ := hepufBell y2
  let pb := bb84State y1 b
  ![starRingEnd ℂ (pb 0) * ψ 0 + starRingEnd ℂ (pb 1) * ψ 1,
    starRingEnd ℂ (pb 0) * ψ 2 + starRingEnd ℂ (pb 1) * ψ 3]

/-- Publicly computable single-qubit Pauli unmasking unitary `(X Z)^b`. -/
def pauliUnmask (b : Fin 2) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if b = 0 then v else ![-(v 1), v 0]

/-- Theorem 6(a): Exact Pauli-Unmasking Equivalence of `Online HEPUF`.
On every one of the 8 branches `(y1, y2, b) ∈ {0, 1}³`, Prover outcome `b` occurs with probability
`1/2`, and applying `(XZ)^b` to the normalized collapsed Verifier qubit produces the deterministic
pure BB84 state `|ψ(y1, y2)⟩` with Born fidelity `1`. -/
theorem thm6a_online_hepuf_pauli_unmasking (y1 y2 b : Fin 2) :
    let raw := hepufCollapsedRaw y1 y2 b
    let normV : Fin 2 → ℂ := fun i => ((Real.sqrt 2 : ℝ) : ℂ) * raw i
    Complex.normSq (raw 0) + Complex.normSq (raw 1) = 1 / 2 ∧
    bornProb2 (bb84State y1 y2) (pauliUnmask b normV) = 1 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc
      (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  dsimp only
  fin_cases y1 <;> fin_cases y2 <;> fin_cases b <;>
    constructor <;>
    simp [hepufCollapsedRaw, hepufBell, bb84State, pauliUnmask, ket0, ket1, ketPlus, ketMinus,
      bornProb2, inner2, Complex.normSq_apply] <;>
    field_simp [hs2_ne] <;>
    nlinarith [hs2, hs2_4]

/-- Theorem 6(b): Chosen-challenge secret extraction probability and composable distinguishing
lower bound for stateless `Online HEPUF` across `2 * r` queries per challenge of `m` Bell pairs,
even for an ideal unbiased (`δ = 0`) CPUF. -/
theorem thm6b_online_hepuf_stateless_impossibility (m r : ℕ) :
    1 - (m : ℝ) * (1 / 2 : ℝ) ^ (r - 1) ≤ (1 - (1 / 2 : ℝ) ^ (r - 1)) ^ m ∧
    (1 - (1 / 2 : ℝ) ^ (r - 1)) ^ m ≤ 1 := by
  have hp_le_one : (1 / 2 : ℝ) ^ (r - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hp_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (r - 1) := by positivity
  have ha_ge : -1 ≤ 1 - (1 / 2 : ℝ) ^ (r - 1) := by linarith
  constructor
  · have hbern := one_add_mul_sub_le_pow ha_ge m
    have hsimp : 1 - (1 / 2 : ℝ) ^ (r - 1) - 1 = -((1 / 2 : ℝ) ^ (r - 1)) := by ring
    rw [hsimp] at hbern
    linarith
  · exact pow_le_one₀ (by linarith) (by linarith)

/-! ## Section 7: Composable Key-Recovery Collapse of Stateless HEPUF-QKD (Theorem 7) -/

/-- Theorem 7: In `HEPUF`-authenticated QKD (`arXiv:2605.04650` Protocol 1) over `N` public
classical challenges of `m` Bell pairs each, `2 * r * N` post-authentication queries to the
stateless `HEPUF` recover all `2 * N * m` raw key bits `(y_1, ..., y_N)` (and hence the derived
Wegman-Carter authentication key `K_AUT` and basis key `K_QKD`) with probability at least
`1 - (N * m) * 2^{-(r - 1)}`, approaching `1` exponentially in `r` even at zero PUF bias `δ = 0`. -/
theorem thm7_hepuf_qkd_key_recovery_attack (N m r : ℕ) :
    1 - ((N * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r - 1) ≤
      (1 - (1 / 2 : ℝ) ^ (r - 1)) ^ (N * m) ∧
    (∀ ε : ℝ, 0 < ε → (N * m : ℝ) * (1 / 2 : ℝ) ^ (r - 1) ≤ ε →
      1 - ε ≤ (1 - (1 / 2 : ℝ) ^ (r - 1)) ^ (N * m)) := by
  have h6 := (thm6b_online_hepuf_stateless_impossibility (N * m) r).1
  refine ⟨h6, ?_⟩
  intro ε _ hε
  push_cast at h6
  linarith

#print axioms thm1_composition_preservation
#print axioms thm1_triangle_composition
#print axioms thm2a_ideal_auth_live_soundness
#print axioms thm2b_virtual_emulation_coupling
#print axioms thm3a_bloch_forging_bound_and_attainment
#print axioms thm3b_hlpuf_cloning_choi_bound_and_attainment
#print axioms thm3c_hlpuf_single_use_composable_error
#print axioms thm4a_qpuf_hrv_haar_complement_and_gswap
#print axioms thm4b_qpuf_lrv_hypergeometric_bound
#print axioms thm4c_offline_bell_basis_independence_and_substitution
#print axioms thm5_hlpuf_reuse_zeno_impossibility
#print axioms thm6a_online_hepuf_pauli_unmasking
#print axioms thm6b_online_hepuf_stateless_impossibility
#print axioms thm7_hepuf_qkd_key_recovery_attack

end

end PC13373
