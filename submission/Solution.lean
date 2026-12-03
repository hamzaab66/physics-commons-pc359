import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ComplexOrder Matrix Matrix.Norms.Operator

namespace PC000359

abbrev ModeQuadratures (n : ℕ) := Fin n × Fin 2
abbrev JointQuadratures (n : ℕ) := Fin 2 ⊕ ModeQuadratures n

/-- Commutation matrix for a single position and momentum pair. -/
def singleModeForm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- A direct sum of one commutation matrix per mode. -/
def modeForm (n : ℕ) : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ :=
  fun i j => if i.1 = j.1 then singleModeForm i.2 j.2 else 0

/-- A field bundle enters the controller, propagates to the plant, and returns to the controller.
The loss ports are separate from this routing. -/
structure FeedbackLoop (n m : ℕ) where
  plantHamiltonian : Matrix (Fin 2) (Fin 2) ℝ
  plantHamiltonian_symmetric : plantHamiltonianᵀ = plantHamiltonian
  controllerHamiltonian : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ
  controllerHamiltonian_symmetric : controllerHamiltonianᵀ = controllerHamiltonian
  plantCoupling : Matrix (ModeQuadratures m) (Fin 2) ℝ
  outboundCoupling : Matrix (ModeQuadratures m) (ModeQuadratures n) ℝ
  returnCoupling : Matrix (ModeQuadratures m) (ModeQuadratures n) ℝ

/-- Physical controller covariance in the convention with identity vacuum covariance. -/
def IsGaussianCovariance {n : ℕ} (V : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ) : Prop :=
  Vᵀ = V ∧ ((V.map Complex.ofReal) + Complex.I • ((modeForm n).map Complex.ofReal)).PosSemidef

/-- Closed-loop drift from instantaneous field routing, with independent loss on every mode. -/
noncomputable def drift {n m : ℕ} (loop : FeedbackLoop n m) (γ : ℝ) :
    Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
  let Jp := singleModeForm
  let Jc := modeForm n
  let Jf := modeForm m
  let Cp := loop.plantCoupling
  let C₁ := loop.outboundCoupling
  let C₂ := loop.returnCoupling
  Matrix.fromBlocks
    (Jp * (loop.plantHamiltonian + (1 / 2 : ℝ) • (Cpᵀ * Jf * Cp)))
    (Jp * Cpᵀ * Jf * C₁)
    (Jc * C₂ᵀ * Jf * Cp)
    (Jc * (loop.controllerHamiltonian + (1 / 2 : ℝ) • (C₁ᵀ * Jf * C₁ + C₂ᵀ * Jf * C₂) +
      C₂ᵀ * Jf * C₁)) - (γ / 2) • 1

/-- The two row blocks couple to the same incident vacuum field bundle. -/
noncomputable def fieldNoiseMatrix {n m : ℕ} (loop : FeedbackLoop n m) :
    Matrix (JointQuadratures n) (ModeQuadratures m) ℝ :=
  Matrix.fromRows
    (singleModeForm * loop.plantCouplingᵀ * modeForm m)
    (modeForm n * (loop.outboundCoupling + loop.returnCoupling)ᵀ * modeForm m)

/-- Covariance diffusion from the coupled field bundle and the independent loss ports. -/
noncomputable def diffusion {n m : ℕ} (loop : FeedbackLoop n m) (γ : ℝ) :
    Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
  let B := fieldNoiseMatrix loop
  B * Bᵀ + γ • 1

/-- The exact linear propagator of the autonomous joint drift. -/
noncomputable def flow {n m : ℕ} (loop : FeedbackLoop n m) (γ t : ℝ) :
    Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
  NormedSpace.exp (t • drift loop γ)

/-- The plant-to-plant gain is the upper left block of the joint propagator. -/
noncomputable def plantGain {n m : ℕ} (loop : FeedbackLoop n m) (γ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (flow loop γ t).toBlocks₁₁

/-- The plant noise is the propagated controller covariance plus integrated vacuum diffusion,
projected onto the plant quadratures. -/
noncomputable def plantNoise {n m : ℕ} (loop : FeedbackLoop n m)
    (V : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ) (γ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let E := flow loop γ
  let initial : Matrix (JointQuadratures n) (JointQuadratures n) ℝ := Matrix.fromBlocks 0 0 0 V
  let accumulated := ∫ u in (0 : ℝ)..t, E u * diffusion loop γ * (E u)ᵀ
  (E t * initial * (E t)ᵀ + accumulated).toBlocks₁₁

end PC000359

namespace PC000359Proof

open PC000359

/-- Joint symplectic form on the plant plus n controller modes. -/
def jointForm (n : ℕ) : Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
  Matrix.fromBlocks singleModeForm 0 0 (modeForm n)

/-- Autonomous closed-loop drift prior to adding uniform mode loss `- (γ/2) • 1`. -/
noncomputable def drift0 {n m : ℕ} (loop : FeedbackLoop n m) :
    Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
  let Jp := singleModeForm
  let Jc := modeForm n
  let Jf := modeForm m
  let Cp := loop.plantCoupling
  let C₁ := loop.outboundCoupling
  let C₂ := loop.returnCoupling
  Matrix.fromBlocks
    (Jp * (loop.plantHamiltonian + (1 / 2 : ℝ) • (Cpᵀ * Jf * Cp)))
    (Jp * Cpᵀ * Jf * C₁)
    (Jc * C₂ᵀ * Jf * Cp)
    (Jc * (loop.controllerHamiltonian + (1 / 2 : ℝ) • (C₁ᵀ * Jf * C₁ + C₂ᵀ * Jf * C₂) +
      C₂ᵀ * Jf * C₁))

lemma drift_eq_drift0_sub {n m : ℕ} (loop : FeedbackLoop n m) (γ : ℝ) :
    drift loop γ = drift0 loop - (γ / 2) • 1 := rfl

lemma singleModeForm_transpose : singleModeFormᵀ = -singleModeForm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singleModeForm]

lemma singleModeForm_mul_self : singleModeForm * singleModeForm = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singleModeForm, Matrix.mul_apply, Fin.sum_univ_two]

lemma modeForm_transpose (n : ℕ) : (modeForm n)ᵀ = -modeForm n := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, modeForm]
  by_cases h : i₁ = j₁
  · subst h
    simp only [↓reduceIte]
    have ht := congr_fun (congr_fun singleModeForm_transpose i₂) j₂
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using ht
  · have h' : j₁ ≠ i₁ := Ne.symm h
    simp [h, h']

lemma modeForm_mul_self (n : ℕ) : modeForm n * modeForm n = -1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, modeForm, Matrix.neg_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have h1 : ∀ k₁ : Fin n,
      (∑ k₂ : Fin 2, (if i₁ = k₁ then singleModeForm i₂ k₂ else 0) *
        (if k₁ = j₁ then singleModeForm k₂ j₂ else 0)) =
      if i₁ = k₁ then (if k₁ = j₁ then ∑ k₂ : Fin 2, singleModeForm i₂ k₂ * singleModeForm k₂ j₂ else 0)
      else 0 := by
    intro k₁
    by_cases h1a : i₁ = k₁ <;> by_cases h1b : k₁ = j₁ <;> simp [h1a, h1b]
  simp_rw [h1]
  rw [Finset.sum_ite_eq Finset.univ i₁]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i₁ = j₁
  · subst hij
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    have hm := congr_fun (congr_fun singleModeForm_mul_self i₂) j₂
    simpa [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply] using hm
  · simp [hij]

lemma jointForm_transpose (n : ℕ) : (jointForm n)ᵀ = -jointForm n := by
  simp [jointForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    singleModeForm_transpose, modeForm_transpose]

lemma fromRows_mul_mul_fromRows_transpose {α₁ α₂ β : Type*} [Fintype β]
    (A : Matrix α₁ β ℝ) (B : Matrix α₂ β ℝ) (M : Matrix β β ℝ) :
    Matrix.fromRows A B * M * (Matrix.fromRows A B)ᵀ =
      Matrix.fromBlocks (A * M * Aᵀ) (A * M * Bᵀ) (B * M * Aᵀ) (B * M * Bᵀ) := by
  ext i j
  cases i <;> cases j <;>
    (simp [Matrix.mul_apply, Matrix.fromBlocks, Matrix.fromRows, Matrix.transpose_apply]; rfl)

lemma drift0_symplectic_identity {n m : ℕ} (loop : FeedbackLoop n m) :
    drift0 loop * jointForm n + jointForm n * (drift0 loop)ᵀ =
      -(fieldNoiseMatrix loop * modeForm m * (fieldNoiseMatrix loop)ᵀ) := by
  unfold drift0 jointForm fieldNoiseMatrix
  dsimp only
  set Jp := singleModeForm
  set Jc := modeForm n
  set Jf := modeForm m
  set Gp := loop.plantHamiltonian
  set Gc := loop.controllerHamiltonian
  set Cp := loop.plantCoupling
  set C₁ := loop.outboundCoupling
  set C₂ := loop.returnCoupling
  have hJpT : Jpᵀ = -Jp := singleModeForm_transpose
  have hJcT : Jcᵀ = -Jc := modeForm_transpose n
  have hJfT : Jfᵀ = -Jf := modeForm_transpose m
  have hJf2 : Jf * Jf = -1 := modeForm_mul_self m
  have hGpT : Gpᵀ = Gp := loop.plantHamiltonian_symmetric
  have hGcT : Gcᵀ = Gc := loop.controllerHamiltonian_symmetric
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, fromRows_mul_mul_fromRows_transpose, Matrix.fromBlocks_neg]
  congr 1
  · -- (1, 1) block
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_transpose, hGpT, hJpT, hJfT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_add, smul_neg, neg_neg, Matrix.mul_assoc]
    have hmul : Cpᵀ * (Jf * (Jf * (Jf * (Cp * Jp)))) = -(Cpᵀ * (Jf * (Cp * Jp))) := by
      calc Cpᵀ * (Jf * (Jf * (Jf * (Cp * Jp))))
          = Cpᵀ * ((Jf * Jf) * (Jf * (Cp * Jp))) := by simp only [Matrix.mul_assoc]
        _ = -(Cpᵀ * (Jf * (Cp * Jp))) := by rw [hJf2]; simp [Matrix.neg_mul, Matrix.mul_neg]
    rw [hmul, Matrix.mul_neg, neg_neg]
    have hhalf : (1 / 2 : ℝ) • (Jp * (Cpᵀ * (Jf * (Cp * Jp)))) +
        (1 / 2 : ℝ) • (Jp * (Cpᵀ * (Jf * (Cp * Jp)))) =
        Jp * (Cpᵀ * (Jf * (Cp * Jp))) := by
      rw [← add_smul]; norm_num
    calc Jp * (Gp * Jp) + (1 / 2 : ℝ) • (Jp * (Cpᵀ * (Jf * (Cp * Jp)))) +
          (-(Jp * (Gp * Jp)) + (1 / 2 : ℝ) • (Jp * (Cpᵀ * (Jf * (Cp * Jp)))))
        = (1 / 2 : ℝ) • (Jp * (Cpᵀ * (Jf * (Cp * Jp)))) +
          (1 / 2 : ℝ) • (Jp * (Cpᵀ * (Jf * (Cp * Jp)))) := by abel
      _ = Jp * (Cpᵀ * (Jf * (Cp * Jp))) := hhalf
  · -- (1, 2) block
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
      hJcT, hJfT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc]
    have h1 : Jf * (Jf * (Jf * (C₁ * Jc))) = -(Jf * (C₁ * Jc)) := by
      calc Jf * (Jf * (Jf * (C₁ * Jc)))
          = (Jf * Jf) * (Jf * (C₁ * Jc)) := by simp only [Matrix.mul_assoc]
        _ = -(Jf * (C₁ * Jc)) := by rw [hJf2]; simp
    have h2 : Jf * (Jf * (Jf * (C₂ * Jc))) = -(Jf * (C₂ * Jc)) := by
      calc Jf * (Jf * (Jf * (C₂ * Jc)))
          = (Jf * Jf) * (Jf * (C₂ * Jc)) := by simp only [Matrix.mul_assoc]
        _ = -(Jf * (C₂ * Jc)) := by rw [hJf2]; simp
    rw [h1, h2]
    simp only [Matrix.mul_neg, neg_neg]
  · -- (2, 1) block
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
      hJpT, hJfT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc]
    have h1 : Jf * (Jf * (Jf * (Cp * Jp))) = -(Jf * (Cp * Jp)) := by
      calc Jf * (Jf * (Jf * (Cp * Jp)))
          = (Jf * Jf) * (Jf * (Cp * Jp)) := by simp only [Matrix.mul_assoc]
        _ = -(Jf * (Cp * Jp)) := by rw [hJf2]; simp
    rw [h1]
    simp only [Matrix.mul_neg]
    abel
  · -- (2, 2) block
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add,
      Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_transpose, hGcT, hJcT, hJfT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_add, smul_add, smul_neg, neg_neg, Matrix.mul_assoc]
    have h1 : Jf * (Jf * (Jf * (C₁ * Jc))) = -(Jf * (C₁ * Jc)) := by
      calc Jf * (Jf * (Jf * (C₁ * Jc)))
          = (Jf * Jf) * (Jf * (C₁ * Jc)) := by simp only [Matrix.mul_assoc]
        _ = -(Jf * (C₁ * Jc)) := by rw [hJf2]; simp
    have h2 : Jf * (Jf * (Jf * (C₂ * Jc))) = -(Jf * (C₂ * Jc)) := by
      calc Jf * (Jf * (Jf * (C₂ * Jc)))
          = (Jf * Jf) * (Jf * (C₂ * Jc)) := by simp only [Matrix.mul_assoc]
        _ = -(Jf * (C₂ * Jc)) := by rw [hJf2]; simp
    rw [h1, h2]
    simp only [Matrix.mul_neg, neg_neg]
    have hhalf1 : (1 / 2 : ℝ) • (Jc * (C₁ᵀ * (Jf * (C₁ * Jc)))) +
        (1 / 2 : ℝ) • (Jc * (C₁ᵀ * (Jf * (C₁ * Jc)))) =
        Jc * (C₁ᵀ * (Jf * (C₁ * Jc))) := by
      rw [← add_smul]; norm_num
    have hhalf2 : (1 / 2 : ℝ) • (Jc * (C₂ᵀ * (Jf * (C₂ * Jc)))) +
        (1 / 2 : ℝ) • (Jc * (C₂ᵀ * (Jf * (C₂ * Jc)))) =
        Jc * (C₂ᵀ * (Jf * (C₂ * Jc))) := by
      rw [← add_smul]; norm_num
    calc Jc * (Gc * Jc) +
          ((1 / 2 : ℝ) • (Jc * (C₁ᵀ * (Jf * (C₁ * Jc)))) +
            (1 / 2 : ℝ) • (Jc * (C₂ᵀ * (Jf * (C₂ * Jc))))) +
          Jc * (C₂ᵀ * (Jf * (C₁ * Jc))) +
          (-(Jc * (Gc * Jc)) +
            ((1 / 2 : ℝ) • (Jc * (C₁ᵀ * (Jf * (C₁ * Jc)))) +
              (1 / 2 : ℝ) • (Jc * (C₂ᵀ * (Jf * (C₂ * Jc))))) +
            Jc * (C₁ᵀ * (Jf * (C₂ * Jc))))
        = ((1 / 2 : ℝ) • (Jc * (C₁ᵀ * (Jf * (C₁ * Jc)))) +
            (1 / 2 : ℝ) • (Jc * (C₁ᵀ * (Jf * (C₁ * Jc))))) +
          ((1 / 2 : ℝ) • (Jc * (C₂ᵀ * (Jf * (C₂ * Jc)))) +
            (1 / 2 : ℝ) • (Jc * (C₂ᵀ * (Jf * (C₂ * Jc))))) +
          Jc * (C₁ᵀ * (Jf * (C₂ * Jc))) +
          Jc * (C₂ᵀ * (Jf * (C₁ * Jc))) := by abel
      _ = Jc * (C₁ᵀ * (Jf * (C₁ * Jc))) + Jc * (C₂ᵀ * (Jf * (C₂ * Jc))) +
          Jc * (C₁ᵀ * (Jf * (C₂ * Jc))) + Jc * (C₂ᵀ * (Jf * (C₁ * Jc))) := by
          rw [hhalf1, hhalf2]
      _ = Jc * (C₁ᵀ * (Jf * (C₁ * Jc))) + Jc * (C₂ᵀ * (Jf * (C₁ * Jc))) +
          (Jc * (C₁ᵀ * (Jf * (C₂ * Jc))) + Jc * (C₂ᵀ * (Jf * (C₂ * Jc)))) := by abel

lemma drift_symplectic_identity {n m : ℕ} (loop : FeedbackLoop n m) (γ : ℝ) :
    drift loop γ * jointForm n + jointForm n * (drift loop γ)ᵀ =
      -(fieldNoiseMatrix loop * modeForm m * (fieldNoiseMatrix loop)ᵀ) - γ • jointForm n := by
  rw [drift_eq_drift0_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  have h1 := drift0_symplectic_identity loop
  have h2 : (γ / 2) • jointForm n + (γ / 2) • jointForm n = γ • jointForm n := by
    rw [← add_smul]; ring_nf
  calc drift0 loop * jointForm n - (γ / 2) • jointForm n +
        (jointForm n * (drift0 loop)ᵀ - (γ / 2) • jointForm n)
      = (drift0 loop * jointForm n + jointForm n * (drift0 loop)ᵀ) -
        ((γ / 2) • jointForm n + (γ / 2) • jointForm n) := by abel
    _ = -(fieldNoiseMatrix loop * modeForm m * (fieldNoiseMatrix loop)ᵀ) - γ • jointForm n := by
        rw [h1, h2]

/-- Real part of the Hermitian quadratic form `z† M z` for a real matrix `M`. -/
def rform {α : Type*} [Fintype α] (M : Matrix α α ℝ) (z : α → ℂ) : ℝ :=
  (star z ⬝ᵥ (M.map Complex.ofReal).mulVec z).re

/-- Real part of the Hermitian form `z† (i M) z` for a real matrix `M`. -/
def iform {α : Type*} [Fintype α] (M : Matrix α α ℝ) (z : α → ℂ) : ℝ :=
  (star z ⬝ᵥ (Complex.I • M.map Complex.ofReal).mulVec z).re

lemma rform_add {α : Type*} [Fintype α] (M₁ M₂ : Matrix α α ℝ) (z : α → ℂ) :
    rform (M₁ + M₂) z = rform M₁ z + rform M₂ z := by
  simp [rform, Matrix.map_add, Matrix.add_mulVec, dotProduct_add]

lemma rform_smul {α : Type*} [Fintype α] (c : ℝ) (M : Matrix α α ℝ) (z : α → ℂ) :
    rform (c • M) z = c * rform M z := by
  have hmap : (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by
    ext i j; simp
  simp [rform, hmap, Matrix.smul_mulVec, dotProduct_smul]

lemma rform_neg {α : Type*} [Fintype α] (M : Matrix α α ℝ) (z : α → ℂ) :
    rform (-M) z = -rform M z := by
  simpa using rform_smul (-1 : ℝ) M z

lemma iform_add {α : Type*} [Fintype α] (M₁ M₂ : Matrix α α ℝ) (z : α → ℂ) :
    iform (M₁ + M₂) z = iform M₁ z + iform M₂ z := by
  simp [iform, Matrix.map_add, smul_add, Matrix.add_mulVec, dotProduct_add]

lemma iform_sub {α : Type*} [Fintype α] (M₁ M₂ : Matrix α α ℝ) (z : α → ℂ) :
    iform (M₁ - M₂) z = iform M₁ z - iform M₂ z := by
  simp [iform, Matrix.map_sub, smul_sub, Matrix.sub_mulVec, dotProduct_sub]

lemma iform_smul {α : Type*} [Fintype α] (c : ℝ) (M : Matrix α α ℝ) (z : α → ℂ) :
    iform (c • M) z = c * iform M z := by
  have hmap : Complex.I • (c • M).map Complex.ofReal = (c : ℂ) • (Complex.I • M.map Complex.ofReal) := by
    ext i j; simp [mul_left_comm]
  simp [iform, hmap, Matrix.smul_mulVec, dotProduct_smul]

lemma iform_neg {α : Type*} [Fintype α] (M : Matrix α α ℝ) (z : α → ℂ) :
    iform (-M) z = -iform M z := by
  simpa using iform_smul (-1 : ℝ) M z

noncomputable def rformCLM {α : Type*} [Fintype α] (z : α → ℂ) :
    Matrix α α ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => rform M z
      map_add' := fun M₁ M₂ => rform_add M₁ M₂ z
      map_smul' := fun c M => by simpa using rform_smul c M z }

noncomputable def iformCLM {α : Type*} [Fintype α] (z : α → ℂ) :
    Matrix α α ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => iform M z
      map_add' := fun M₁ M₂ => iform_add M₁ M₂ z
      map_smul' := fun c M => by simpa using iform_smul c M z }

lemma matrix_map_mul_ofReal {p q r : Type*} [Fintype q]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

lemma rform_congr {α β : Type*} [Fintype α] [Fintype β]
    (E : Matrix α β ℝ) (M : Matrix β β ℝ) (z : α → ℂ) :
    rform (E * M * Eᵀ) z = rform M ((Eᵀ.map Complex.ofReal).mulVec z) := by
  unfold rform
  congr 1
  have hE : (E.map Complex.ofReal)ᴴ = Eᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmap : (E * M * Eᵀ).map Complex.ofReal =
      E.map Complex.ofReal * M.map Complex.ofReal * Eᵀ.map Complex.ofReal := by
    rw [matrix_map_mul_ofReal, matrix_map_mul_ofReal]
  rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar : star (Eᵀ.map Complex.ofReal *ᵥ z) = star z ᵥ* E.map Complex.ofReal := by
    rw [← hE, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hstar]

lemma iform_congr {α β : Type*} [Fintype α] [Fintype β]
    (E : Matrix α β ℝ) (M : Matrix β β ℝ) (z : α → ℂ) :
    iform (E * M * Eᵀ) z = iform M ((Eᵀ.map Complex.ofReal).mulVec z) := by
  unfold iform
  congr 1
  have hE : (E.map Complex.ofReal)ᴴ = Eᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmap : Complex.I • (E * M * Eᵀ).map Complex.ofReal =
      E.map Complex.ofReal * (Complex.I • M.map Complex.ofReal) * Eᵀ.map Complex.ofReal := by
    rw [matrix_map_mul_ofReal, matrix_map_mul_ofReal]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar : star (Eᵀ.map Complex.ofReal *ᵥ z) = star z ᵥ* E.map Complex.ofReal := by
    rw [← hE, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hstar]

lemma singleMode_uncertainty (w : ℝ) (hw1 : -1 ≤ w) (hw2 : w ≤ 1) (v : Fin 2 → ℂ) :
    0 ≤ rform (1 : Matrix (Fin 2) (Fin 2) ℝ) v - w * iform singleModeForm v := by
  have hid :
      rform (1 : Matrix (Fin 2) (Fin 2) ℝ) v - w * iform singleModeForm v =
        ((1 + w) / 2) * Complex.normSq (v 0 - Complex.I * v 1) +
        ((1 - w) / 2) * Complex.normSq (v 0 + Complex.I * v 1) := by
    simp [rform, iform, singleModeForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.normSq_apply]
    ring
  rw [hid]
  have h1 : 0 ≤ (1 + w) / 2 := by linarith
  have h2 : 0 ≤ (1 - w) / 2 := by linarith
  have hn1 : 0 ≤ Complex.normSq (v 0 - Complex.I * v 1) := Complex.normSq_nonneg _
  have hn2 : 0 ≤ Complex.normSq (v 0 + Complex.I * v 1) := Complex.normSq_nonneg _
  positivity

lemma modeForm_uncertainty (m : ℕ) (w : ℝ) (hw1 : -1 ≤ w) (hw2 : w ≤ 1)
    (v : ModeQuadratures m → ℂ) :
    0 ≤ rform (1 : Matrix (ModeQuadratures m) (ModeQuadratures m) ℝ) v -
      w * iform (modeForm m) v := by
  have h1 : rform (1 : Matrix (ModeQuadratures m) (ModeQuadratures m) ℝ) v =
      ∑ k : Fin m, rform (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun a => v (k, a)) := by
    have hmap_m : ((1 : Matrix (ModeQuadratures m) (ModeQuadratures m) ℝ).map Complex.ofReal) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hmap_2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simp only [rform, hmap_m, hmap_2, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type, Complex.re_sum]
    rfl
  have h2 : iform (modeForm m) v =
      ∑ k : Fin m, iform singleModeForm (fun a => v (k, a)) := by
    simp only [iform, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply,
      modeForm, smul_eq_mul, Fintype.sum_prod_type, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro a _
    congr 2
    have hsum : ∀ k' : Fin m,
        (∑ b : Fin 2, Complex.I * ((if k = k' then singleModeForm a b else 0 : ℝ) : ℂ) * v (k', b)) =
        if k = k' then ∑ b : Fin 2, Complex.I * ((singleModeForm a b : ℝ) : ℂ) * v (k, b) else 0 := by
      intro k'
      by_cases hkk : k = k'
      · subst hkk; simp
      · simp [hkk]
    simp_rw [hsum]
    rw [Finset.sum_ite_eq Finset.univ k]
    simp
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun k _ => singleMode_uncertainty w hw1 hw2 (fun a => v (k, a))

lemma rform_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) (v : α ⊕ β → ℂ) :
    rform (Matrix.fromBlocks A 0 0 D) v =
      rform A (v ∘ Sum.inl) + rform D (v ∘ Sum.inr) := by
  simp [rform, dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type]

lemma iform_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) (v : α ⊕ β → ℂ) :
    iform (Matrix.fromBlocks A 0 0 D) v =
      iform A (v ∘ Sum.inl) + iform D (v ∘ Sum.inr) := by
  simp [iform, dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type]

lemma jointForm_uncertainty (n : ℕ) (v : JointQuadratures n → ℂ) :
    0 ≤ rform (1 : Matrix (JointQuadratures n) (JointQuadratures n) ℝ) v -
      iform (jointForm n) v := by
  have hone : (1 : Matrix (JointQuadratures n) (JointQuadratures n) ℝ) =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        (1 : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [hone, jointForm, rform_fromBlocks_diag, iform_fromBlocks_diag]
  have h1 := singleMode_uncertainty 1 (by norm_num) (by norm_num) (v ∘ Sum.inl)
  have h2 := modeForm_uncertainty n 1 (by norm_num) (by norm_num) (v ∘ Sum.inr)
  simp only [one_mul] at h1 h2
  linarith

lemma rform_star {α : Type*} [Fintype α] (M : Matrix α α ℝ) (y : α → ℂ) :
    rform M (star y) = rform M y := by
  unfold rform
  have h : star (star y) ⬝ᵥ (M.map Complex.ofReal).mulVec (star y) =
      star (star y ⬝ᵥ (M.map Complex.ofReal).mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
      map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  rw [h, Complex.star_def, Complex.conj_re]

lemma iform_star {α : Type*} [Fintype α] (M : Matrix α α ℝ) (y : α → ℂ) :
    iform M (star y) = -iform M y := by
  unfold iform
  have h : star (star y) ⬝ᵥ (Complex.I • M.map Complex.ofReal).mulVec (star y) =
      -star (star y ⬝ᵥ (Complex.I • M.map Complex.ofReal).mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply,
      Pi.star_apply, smul_eq_mul, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [h, Complex.neg_re, Complex.star_def, Complex.conj_re]

lemma controller_weighted_pos {n : ℕ}
    (V : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ)
    (hV : IsGaussianCovariance V) (p : ℝ) (hp1 : -1 ≤ p) (hp2 : p ≤ 1)
    (y : ModeQuadratures n → ℂ) :
    0 ≤ rform V y + p * iform (modeForm n) y := by
  have hpos : ∀ z : ModeQuadratures n → ℂ, 0 ≤ rform V z + iform (modeForm n) z := by
    intro z
    have hpsd := hV.2.dotProduct_mulVec_nonneg z
    have hre : 0 ≤ (star z ⬝ᵥ (V.map Complex.ofReal + Complex.I • (modeForm n).map Complex.ofReal).mulVec z).re := by
      exact (Complex.le_def.mp hpsd).1
    simpa [rform, iform, Matrix.add_mulVec, dotProduct_add] using hre
  have hplus := hpos y
  have hminus : 0 ≤ rform V y - iform (modeForm n) y := by
    have hstar := hpos (star y)
    rw [rform_star V y, iform_star (modeForm n) y] at hstar
    linarith
  have h1 : 0 ≤ (1 + p) / 2 := by linarith
  have h2 : 0 ≤ (1 - p) / 2 := by linarith
  have hcomb : rform V y + p * iform (modeForm n) y =
      ((1 + p) / 2) * (rform V y + iform (modeForm n) y) +
      ((1 - p) / 2) * (rform V y - iform (modeForm n) y) := by ring
  rw [hcomb]
  positivity

/-- Derivative of the autonomous flow `u ↦ exp(u • A)`. -/
lemma hasDerivAt_flow {n m : ℕ} (loop : FeedbackLoop n m) (γ u : ℝ) :
    HasDerivAt (fun s : ℝ => flow loop γ s) (flow loop γ u * drift loop γ) u := by
  unfold flow
  exact hasDerivAt_exp_smul_const (drift loop γ) u

lemma hasDerivAt_flow_symplectic {n m : ℕ} (loop : FeedbackLoop n m) (γ u : ℝ) :
    HasDerivAt
      (fun s : ℝ => flow loop γ s * jointForm n * (flow loop γ s)ᵀ)
      (flow loop γ u * (drift loop γ * jointForm n + jointForm n * (drift loop γ)ᵀ) *
        (flow loop γ u)ᵀ) u := by
  set E := flow loop γ
  set A := drift loop γ
  set Ω := jointForm n
  have hE : HasDerivAt E (E u * A) u := hasDerivAt_flow loop γ u
  have hL : HasDerivAt (fun s => E s * Ω) ((E u * A) * Ω) u := hE.mul_const Ω
  let trCLM : Matrix (JointQuadratures n) (JointQuadratures n) ℝ →L[ℝ]
      Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  have hR : HasDerivAt (fun s => (E s)ᵀ) ((E u * A)ᵀ) u :=
    trCLM.hasFDerivAt.comp_hasDerivAt u hE
  have hprod := hL.mul hR
  have hrew : (E u * A * Ω) * (E u)ᵀ + (E u * Ω) * (E u * A)ᵀ =
      E u * (A * Ω + Ω * Aᵀ) * (E u)ᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rwa [hrew] at hprod

lemma singleMode_det_form (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X * singleModeForm * Xᵀ = X.det • singleModeForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleModeForm, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

lemma plantNoise_symmetric {n m : ℕ} (loop : FeedbackLoop n m)
    (V : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ) (hV : IsGaussianCovariance V)
    (γ t : ℝ) :
    (plantNoise loop V γ t)ᵀ = plantNoise loop V γ t := by
  unfold plantNoise
  set E := flow loop γ
  set initial : Matrix (JointQuadratures n) (JointQuadratures n) ℝ := Matrix.fromBlocks 0 0 0 V
  set Q := diffusion loop γ
  have hinitT : initialᵀ = initial := by
    simp [initial, Matrix.fromBlocks_transpose, hV.1]
  have hQT : Qᵀ = Q := by
    simp [Q, diffusion, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]
  have hterm1T : (E t * initial * (E t)ᵀ)ᵀ = E t * initial * (E t)ᵀ := by
    simp [Matrix.transpose_mul, hinitT, Matrix.mul_assoc]
  let trCLM : Matrix (JointQuadratures n) (JointQuadratures n) ℝ →L[ℝ]
      Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  have hcont : Continuous (fun u : ℝ => E u * Q * (E u)ᵀ) := by
    have hEcont : Continuous E := by
      unfold E flow
      exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (hEcont.mul continuous_const).mul (trCLM.continuous.comp hEcont)
  have haccT : (∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ)ᵀ = ∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ := by
    have hcomm := trCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    refine hcomm.symm.trans ?_
    congr 1
    ext u i j
    have hsym : (E u * Q * (E u)ᵀ)ᵀ = E u * Q * (E u)ᵀ := by
      simp [Matrix.transpose_mul, hQT, Matrix.mul_assoc]
    exact congr_fun (congr_fun hsym i) j
  have hfullT :
      (E t * initial * (E t)ᵀ + ∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ)ᵀ =
      E t * initial * (E t)ᵀ + ∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ := by
    rw [Matrix.transpose_add, hterm1T, haccT]
  ext i j
  have := congr_fun (congr_fun hfullT (Sum.inl i)) (Sum.inl j)
  simpa [Matrix.toBlocks₁₁, Matrix.transpose_apply] using this

lemma det_ge_sq_of_form_nonneg (Y : Matrix (Fin 2) (Fin 2) ℝ) (hY : Yᵀ = Y) (α : ℝ)
    (hform : ∀ z : Fin 2 → ℂ, 0 ≤ rform Y z - α * iform singleModeForm z) :
    α ^ 2 ≤ Y.det := by
  set a := Y 0 0
  set b := Y 0 1
  set d := Y 1 1
  have hba : Y 1 0 = b := by
    have := congr_fun (congr_fun hY 0) 1
    simpa [Matrix.transpose_apply] using this
  have hdet : Y.det = a * d - b ^ 2 := by
    simp [Matrix.det_fin_two, a, b, d, hba, sq]
  rw [hdet]
  have ha : 0 ≤ a := by
    have h0 := hform ![1, 0]
    simpa [rform, iform, singleModeForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, a] using h0
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_sub]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < b ^ 2 + α ^ 2 := by linarith
    set r : ℝ := (d + 1) / (2 * (b ^ 2 + α ^ 2))
    let z : Fin 2 → ℂ := ![(-r : ℂ) * ((b : ℂ) - Complex.I * (α : ℂ)), 1]
    have hz := hform z
    have hcalc : rform Y z - α * iform singleModeForm z =
        -2 * r * (b ^ 2 + α ^ 2) + d := by
      simp [rform, iform, singleModeForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        z, a, b, d, hba, ha0]
      ring
    rw [hcalc] at hz
    have hcancel : 2 * r * (b ^ 2 + α ^ 2) = d + 1 := by
      dsimp [r]
      field_simp [hpos.ne']
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let z : Fin 2 → ℂ := ![-(b : ℂ) + Complex.I * (α : ℂ), (a : ℂ)]
    have hz := hform z
    have hcalc : rform Y z - α * iform singleModeForm z = a * (a * d - b ^ 2 - α ^ 2) := by
      simp [rform, iform, singleModeForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        z, a, b, d, hba]
      ring
    rw [hcalc] at hz
    nlinarith

lemma plant_ppt_form_nonneg {n m : ℕ} (loop : FeedbackLoop n m)
    (V : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ) (hV : IsGaussianCovariance V)
    (γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t) (zp : Fin 2 → ℂ) :
    let η := Real.exp (-(γ * t))
    let p := (1 - η) / (1 + η)
    0 ≤ rform (plantNoise loop V γ t) zp -
      p * (1 + (plantGain loop γ t).det) * iform singleModeForm zp := by
  intro η p
  set E := flow loop γ
  set A := drift loop γ
  set B := fieldNoiseMatrix loop
  set Q := diffusion loop γ
  set Ω := jointForm n
  set Jf := modeForm m
  set Jc := modeForm n
  set z : JointQuadratures n → ℂ := Sum.elim zp 0
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt_one : η < 1 := by
    have : -(γ * t) < 0 := by nlinarith
    exact Real.exp_lt_one_iff.mpr this
  have h1η_pos : 0 < 1 + η := by linarith
  have hp_pos : 0 < p := div_pos (by linarith) h1η_pos
  have hp_lt_one : p < 1 := by
    rw [div_lt_one h1η_pos]; linarith
  -- Scalar weight w(u) = 1 - (2 η / (1 + η)) exp(γ u) on [0, t]
  let w : ℝ → ℝ := fun u => 1 - (2 * η / (1 + η)) * Real.exp (γ * u)
  let w' : ℝ → ℝ := fun u => -((2 * η / (1 + η)) * (γ * Real.exp (γ * u)))
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (w' u) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ => γ * s) γ u := by
      simpa using (hasDerivAt_id u).const_mul γ
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (γ * s)) (Real.exp (γ * u) * γ) u :=
      (Real.hasDerivAt_exp (γ * u)).comp u hlin
    have hmul : HasDerivAt (fun s : ℝ => (2 * η / (1 + η)) * Real.exp (γ * s))
        ((2 * η / (1 + η)) * (Real.exp (γ * u) * γ)) u :=
      hexp.const_mul (2 * η / (1 + η))
    have hsub : HasDerivAt w (0 - (2 * η / (1 + η)) * (Real.exp (γ * u) * γ)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub hmul
    convert hsub using 1
    dsimp [w']
    ring
  have hw_ode : ∀ u : ℝ, w' u - γ * w u = -γ := by
    intro u
    dsimp [w, w']
    ring
  have hw0 : w 0 = p := by
    dsimp [w, p]
    rw [mul_zero, Real.exp_zero, mul_one]
    field_simp [h1η_pos.ne']
    ring
  have hwt : w t = -p := by
    dsimp [w, p, η]
    have hexp : Real.exp (-(γ * t)) * Real.exp (γ * t) = 1 := by
      rw [← Real.exp_add]; simp
    field_simp [h1η_pos.ne']
    nlinarith
  have hw_bounds : ∀ u ∈ Set.Icc (0 : ℝ) t, -1 ≤ w u ∧ w u ≤ 1 := by
    intro u hu
    have hge1 : 1 ≤ Real.exp (γ * u) := Real.one_le_exp (by nlinarith [hu.1])
    have hle : Real.exp (γ * u) ≤ Real.exp (γ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    have hprod_le : η * Real.exp (γ * u) ≤ 1 := by
      have : η * Real.exp (γ * t) = 1 := by
        dsimp [η]; rw [← Real.exp_add]; simp
      nlinarith
    have hprod_pos : 0 < η * Real.exp (γ * u) := mul_pos hη_pos (Real.exp_pos _)
    constructor
    · dsimp [w]
      have hdiv : (2 * η / (1 + η)) * Real.exp (γ * u) ≤ 2 := by
        rw [show (2 * η / (1 + η)) * Real.exp (γ * u) = 2 * (η * Real.exp (γ * u)) / (1 + η) by ring]
        rw [div_le_iff₀ h1η_pos]
        nlinarith
      linarith
    · dsimp [w]
      have : 0 ≤ (2 * η / (1 + η)) * Real.exp (γ * u) := by positivity
      linarith
  -- FTC for F(u) = w(u) * iform (E u * Ω * (E u)ᵀ) z
  let F : ℝ → ℝ := fun u => w u * iform (E u * Ω * (E u)ᵀ) z
  let F' : ℝ → ℝ := fun u =>
    -γ * iform (E u * Ω * (E u)ᵀ) z - w u * iform (E u * (B * Jf * Bᵀ) * (E u)ᵀ) z
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have hM := hasDerivAt_flow_symplectic loop γ u
    have hif : HasDerivAt (fun s => iform (E s * Ω * (E s)ᵀ) z)
        (iform (E u * (A * Ω + Ω * Aᵀ) * (E u)ᵀ) z) u :=
      (iformCLM z).hasFDerivAt.comp_hasDerivAt u hM
    have hprod := (hw_deriv u).mul hif
    convert hprod using 1
    rw [drift_symplectic_identity loop γ]
    have hlin : E u * (-(B * Jf * Bᵀ) - γ • Ω) * (E u)ᵀ =
        -(E u * (B * Jf * Bᵀ) * (E u)ᵀ) - γ • (E u * Ω * (E u)ᵀ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin, iform_sub, iform_neg, iform_smul]
    have hode := hw_ode u
    nlinarith
  have hE_cont : Continuous E := by
    unfold E flow
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  let trCLM : Matrix (JointQuadratures n) (JointQuadratures n) ℝ →L[ℝ]
      Matrix (JointQuadratures n) (JointQuadratures n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  have hw_cont : Continuous w :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hF'_cont : Continuous F' := by
    have h1 : Continuous (fun u => E u * Ω * (E u)ᵀ) :=
      (hE_cont.mul continuous_const).mul (trCLM.continuous.comp hE_cont)
    have h2 : Continuous (fun u => E u * (B * Jf * Bᵀ) * (E u)ᵀ) :=
      (hE_cont.mul continuous_const).mul (trCLM.continuous.comp hE_cont)
    exact (continuous_const.mul ((iformCLM z).continuous.comp h1)).sub
      (hw_cont.mul ((iformCLM z).continuous.comp h2))
  have hFTC : ∫ u in (0 : ℝ)..t, F' u = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_deriv u) (hF'_cont.intervalIntegrable 0 t)
  -- Pull rform inside the matrix integral
  have hQ_cont : Continuous (fun u => E u * Q * (E u)ᵀ) :=
    (hE_cont.mul continuous_const).mul (trCLM.continuous.comp hE_cont)
  have hQ_rform_int : IntervalIntegrable (fun u => rform (E u * Q * (E u)ᵀ) z) MeasureTheory.volume 0 t :=
    ((rformCLM z).continuous.comp hQ_cont).intervalIntegrable 0 t
  have hrform_int : rform (∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ) z =
      ∫ u in (0 : ℝ)..t, rform (E u * Q * (E u)ᵀ) z :=
    ((rformCLM z).intervalIntegral_comp_comm
      (hQ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)).symm
  -- Combine the two integrals and show integrand >= 0 on [0, t]
  have hint_nonneg :
      0 ≤ rform (∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ) z + (F t - F 0) := by
    rw [hrform_int, ← hFTC, ← intervalIntegral.integral_add hQ_rform_int (hF'_cont.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_nonneg ht.le
    intro u hu
    have hwu := hw_bounds u hu
    set v : JointQuadratures n → ℂ := ((E u)ᵀ.map Complex.ofReal).mulVec z
    set vb : ModeQuadratures m → ℂ := (Bᵀ.map Complex.ofReal).mulVec v
    have hQsplit : rform (E u * Q * (E u)ᵀ) z = rform (B * Bᵀ) v + γ * rform 1 v := by
      rw [rform_congr (E u) Q z]
      change rform (B * Bᵀ + γ • 1) v = _
      rw [rform_add, rform_smul]
    have hB1 : rform (B * Bᵀ) v = rform (1 : Matrix (ModeQuadratures m) (ModeQuadratures m) ℝ) vb := by
      have hBB : B * Bᵀ = B * (1 : Matrix (ModeQuadratures m) (ModeQuadratures m) ℝ) * Bᵀ := by simp
      rw [hBB, rform_congr B 1 v]
    have hBJ : iform (E u * (B * Jf * Bᵀ) * (E u)ᵀ) z = iform Jf vb := by
      rw [iform_congr (E u) (B * Jf * Bᵀ) z, iform_congr B Jf v]
    have hOm : iform (E u * Ω * (E u)ᵀ) z = iform Ω v := iform_congr (E u) Ω z
    dsimp only [F']
    rw [hQsplit, hB1, hBJ, hOm]
    have hterm1 : 0 ≤ rform (1 : Matrix (ModeQuadratures m) (ModeQuadratures m) ℝ) vb - w u * iform Jf vb :=
      modeForm_uncertainty m (w u) hwu.1 hwu.2 vb
    have hterm2 : 0 ≤ rform (1 : Matrix (JointQuadratures n) (JointQuadratures n) ℝ) v - iform Ω v :=
      jointForm_uncertainty n v
    nlinarith
  -- Evaluate F t - F 0 and add the controller covariance contribution
  have hE0 : E 0 = 1 := by
    unfold E flow
    simp
  have hF0 : F 0 = p * iform Ω z := by
    simp [F, hw0, hE0]
  have hFt : F t = -p * iform (E t * Ω * (E t)ᵀ) z := by
    simp [F, hwt]
  -- Decompose (E t)ᵀ *ᵥ z into plant part (Xᵀ *ᵥ zp) and controller part y
  set vT : JointQuadratures n → ℂ := ((E t)ᵀ.map Complex.ofReal).mulVec z
  set xp : Fin 2 → ℂ := vT ∘ Sum.inl
  set yc : ModeQuadratures n → ℂ := vT ∘ Sum.inr
  have hxp : xp = ((plantGain loop γ t)ᵀ.map Complex.ofReal).mulVec zp := by
    ext i
    simp [xp, vT, z, plantGain, E, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₁,
      Matrix.transpose_apply, Fintype.sum_sum_type]
  have hOmz : iform Ω z = iform singleModeForm zp := by
    rw [show Ω = Matrix.fromBlocks singleModeForm 0 0 Jc from rfl, iform_fromBlocks_diag]
    have h0 : z ∘ Sum.inr = 0 := by ext i; rfl
    have h1 : z ∘ Sum.inl = zp := by ext i; rfl
    rw [h0, h1]
    simp [iform]
  have hOmEt : iform (E t * Ω * (E t)ᵀ) z =
      (plantGain loop γ t).det * iform singleModeForm zp + iform Jc yc := by
    rw [iform_congr (E t) Ω z, show Ω = Matrix.fromBlocks singleModeForm 0 0 Jc from rfl,
      iform_fromBlocks_diag]
    change iform singleModeForm xp + iform Jc yc = _
    rw [hxp, ← iform_congr (plantGain loop γ t) singleModeForm zp,
      singleMode_det_form (plantGain loop γ t), iform_smul]
  -- Controller initial term
  set initial : Matrix (JointQuadratures n) (JointQuadratures n) ℝ := Matrix.fromBlocks 0 0 0 V
  have hinit_form : rform (E t * initial * (E t)ᵀ) z = rform V yc := by
    rw [rform_congr (E t) initial z, show initial = Matrix.fromBlocks 0 0 0 V from rfl,
      rform_fromBlocks_diag]
    simp [rform, yc, vT]
  have hctrl_nonneg : 0 ≤ rform V yc + p * iform Jc yc :=
    controller_weighted_pos V hV p (by linarith) hp_lt_one.le yc
  -- Relate plantNoise quadratic form to full matrix quadratic form at z = Sum.elim zp 0
  have hplant_form : rform (plantNoise loop V γ t) zp =
      rform (E t * initial * (E t)ᵀ) z + rform (∫ u in (0 : ℝ)..t, E u * Q * (E u)ᵀ) z := by
    rw [← rform_add]
    unfold plantNoise
    simp [rform, dotProduct, Matrix.mulVec, Matrix.toBlocks₁₁, z, E, Q, initial,
      Fintype.sum_sum_type]
  rw [hF0, hFt, hOmz, hOmEt] at hint_nonneg
  rw [hplant_form, hinit_form]
  nlinarith

end PC000359Proof

open PC000359

/-- The loop's single-mode entanglement degradation is at least that of direct pure loss. -/
theorem coherent_feedback_entanglement_degradation {n m : ℕ} (loop : FeedbackLoop n m)
    (V : Matrix (ModeQuadratures n) (ModeQuadratures n) ℝ) (hV : IsGaussianCovariance V)
    (γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t) :
    let η := Real.exp (-(γ * t))
    (1 - η) ^ 2 * (1 + (plantGain loop γ t).det) ^ 2 ≤
      (1 + η) ^ 2 * (plantNoise loop V γ t).det := by
  intro η
  set p := (1 - η) / (1 + η)
  have h1η_pos : 0 < 1 + η := by
    have := Real.exp_pos (-(γ * t))
    linarith
  have hdet : (p * (1 + (plantGain loop γ t).det)) ^ 2 ≤ (plantNoise loop V γ t).det :=
    PC000359Proof.det_ge_sq_of_form_nonneg
      (plantNoise loop V γ t)
      (PC000359Proof.plantNoise_symmetric loop V hV γ t)
      (p * (1 + (plantGain loop γ t).det))
      (PC000359Proof.plant_ppt_form_nonneg loop V hV γ t hγ ht)
  have hmul : (1 + η) ^ 2 * ((p * (1 + (plantGain loop γ t).det)) ^ 2) ≤
      (1 + η) ^ 2 * (plantNoise loop V γ t).det :=
    mul_le_mul_of_nonneg_left hdet (sq_nonneg _)
  have halg : (1 + η) ^ 2 * ((p * (1 + (plantGain loop γ t).det)) ^ 2) =
      (1 - η) ^ 2 * (1 + (plantGain loop γ t).det) ^ 2 := by
    dsimp [p]
    field_simp [h1η_pos.ne']
  linarith
