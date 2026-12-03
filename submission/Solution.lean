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

lemma modeForm_un
