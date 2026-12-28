module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Planar velocity spaces

We represent an H¹ field by its value and both of its weak first derivatives in
L². Vector tests supported inside the domain characterize the derivatives.
The zero normal trace and divergence condition use scalar tests on the whole
plane, so their restrictions need not vanish at the boundary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace LocalizedBoundary.Spatial

abbrev Plane := ℝ × ℝ
abbrev Vec := EuclideanSpace ℝ (Fin 2)
abbrev H (Ω : Set Plane) := Lp Vec 2 (volume.restrict Ω)
abbrev Jet (Ω : Set Plane) := PiLp 2 (fun _ : Fin 3 => H Ω)

/-- The coordinate vector in the source plane. -/
def axis (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)

/-- The gradient in the two Cartesian coordinates. -/
def gradient (φ : Plane → ℝ) (x : Plane) : Vec :=
  fderiv ℝ φ x (1, 0) • EuclideanSpace.single 0 (1 : ℝ) +
  fderiv ℝ φ x (0, 1) • EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem gradient_zero (φ : Plane → ℝ) (x : Plane) :
    gradient φ x 0 = fderiv ℝ φ x (1, 0) := by
  simp [gradient]

@[simp] theorem gradient_one (φ : Plane → ℝ) (x : Plane) :
    gradient φ x 1 = fderiv ℝ φ x (0, 1) := by
  simp [gradient]

/-- Restrict a continuous, compactly supported test to the domain. -/
def ofTest (Ω : Set Plane) (φ : Plane → Vec) (h : Continuous φ) (k : HasCompactSupport φ) :
    H Ω :=
  (h.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) k).toLp φ

theorem continuous_gradient {φ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (gradient φ) :=
  (((h.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const).add
    (((h.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const)

theorem compact_gradient {φ : Plane → ℝ} (k : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) :=
  ((k.fderiv_apply ℝ (1, 0)).smul_right
    (f' := fun _ => (EuclideanSpace.single 0 (1 : ℝ) : Vec))).add
    ((k.fderiv_apply ℝ (0, 1)).smul_right
      (f' := fun _ => (EuclideanSpace.single 1 (1 : ℝ) : Vec)))

def gradTest (Ω : Set Plane) (φ : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) φ)
    (k : HasCompactSupport φ) : H Ω :=
  ofTest Ω (gradient φ) (continuous_gradient h) (compact_gradient k)

def dirTest (Ω : Set Plane) (φ : Plane → Vec) (h : ContDiff ℝ (⊤ : ℕ∞) φ)
    (k : HasCompactSupport φ) (i : Fin 2) : H Ω :=
  ofTest Ω (fun x => fderiv ℝ φ x (axis i))
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
    (k.fderiv_apply ℝ (axis i))

/-- Divergence free, with zero weak normal trace. -/
def Solenoidal (Ω : Set Plane) : Submodule ℝ (H Ω) where
  carrier := {u | ∀ (φ : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) φ) (k : HasCompactSupport φ),
    ⟪gradTest Ω φ h k, u⟫_ℝ = 0}
  zero_mem' := by intro φ h k; simp
  add_mem' := by
    intro u v hu hv φ h k
    rw [inner_add_right, hu φ h k, hv φ h k, add_zero]
  smul_mem' := by
    intro c u hu φ h k
    rw [inner_smul_right, hu φ h k, mul_zero]

/-- Graph of the two distributional derivatives, with the product L² norm. -/
def H1 (Ω : Set Plane) : Submodule ℝ (Jet Ω) where
  carrier := {u | ∀ (φ : Plane → Vec) (h : ContDiff ℝ (⊤ : ℕ∞) φ) (k : HasCompactSupport φ),
    tsupport φ ⊆ Ω → ∀ i : Fin 2,
    ⟪ofTest Ω φ h.continuous k, u i.succ⟫_ℝ + ⟪dirTest Ω φ h k i, u 0⟫_ℝ = 0}
  zero_mem' := by intro φ h k hs i; simp
  add_mem' := by
    intro u v hu hv φ h k hs i
    rw [PiLp.add_apply, PiLp.add_apply, inner_add_right, inner_add_right, add_add_add_comm,
      hu φ h k hs i, hv φ h k hs i, add_zero]
  smul_mem' := by
    intro c u hu φ h k hs i
    rw [PiLp.smul_apply, PiLp.smul_apply, inner_smul_right, inner_smul_right, ← mul_add,
      hu φ h k hs i, mul_zero]

def coord (Ω : Set Plane) (i : Fin 3) : Jet Ω →L[ℝ] H Ω :=
  PiLp.proj 2 (fun _ : Fin 3 => H Ω) i

/-- The H¹ space of solenoidal, tangent velocities. -/
def X (Ω : Set Plane) : Submodule ℝ (Jet Ω) :=
  H1 Ω ⊓ (Solenoidal Ω).comap (coord Ω 0).toLinearMap

/-- Forgetting the two derivatives gives a continuous linear map into L². -/
def val (Ω : Set Plane) : X Ω →L[ℝ] H Ω :=
  (coord Ω 0).comp (X Ω).subtypeL

@[simp] theorem val_apply (Ω : Set Plane) (u : X Ω) : val Ω u = u.val 0 := rfl

theorem val_mem (Ω : Set Plane) (u : X Ω) : val Ω u ∈ Solenoidal Ω := u.property.2

theorem norm_val_le (Ω : Set Plane) (u : X Ω) : ‖val Ω u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val 0

theorem norm_jet_sq (Ω : Set Plane) (u : Jet Ω) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]

theorem inner_ofTest (Ω : Set Plane) (φ : Plane → Vec) (h : Continuous φ)
    (k : HasCompactSupport φ) (u : H Ω) :
    ⟪ofTest Ω φ h k, u⟫_ℝ = ∫ x in Ω, ⟪φ x, u x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact (h.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) k).coeFn_toLp.comp₂
    (inner ℝ) (Filter.EventuallyEq.refl _ _)

/-- Weak divergence and impermeability in integral form. -/
theorem mem_solenoidal_iff (Ω : Set Plane) (u : H Ω) :
    u ∈ Solenoidal Ω ↔ ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x in Ω, ⟪gradient φ x, u x⟫_ℝ) = 0 := by
  change (∀ φ h k, ⟪gradTest Ω φ h k, u⟫_ℝ = 0) ↔ _
  simp only [gradTest, inner_ofTest]

/-- The first derivatives in a jet are exactly those given by integration by parts. -/
theorem mem_H1_iff (Ω : Set Plane) (u : Jet Ω) :
    u ∈ H1 Ω ↔ ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ i : Fin 2,
      (∫ x in Ω, ⟪φ x, u i.succ x⟫_ℝ) = -(∫ x in Ω, ⟪fderiv ℝ φ x (axis i), u 0 x⟫_ℝ) := by
  change (∀ φ (h : ContDiff ℝ (⊤ : ℕ∞) φ) k, tsupport φ ⊆ Ω → ∀ i : Fin 2,
    ⟪ofTest Ω φ h.continuous k, u i.succ⟫_ℝ + ⟪dirTest Ω φ h k i, u 0⟫_ℝ = 0) ↔ _
  simp only [dirTest, inner_ofTest, add_eq_zero_iff_eq_neg]

theorem isClosed_solenoidal (Ω : Set Plane) : IsClosed (Solenoidal Ω : Set (H Ω)) := by
  change IsClosed {u : H Ω | ∀ φ h k, ⟪gradTest Ω φ h k, u⟫_ℝ = 0}
  simp only [ofPred_forall]
  iterate 3
    apply isClosed_iInter
    intro
  exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem isClosed_H1 (Ω : Set Plane) : IsClosed (H1 Ω : Set (Jet Ω)) := by
  change IsClosed {u : Jet Ω | ∀ φ (h : ContDiff ℝ (⊤ : ℕ∞) φ) k, tsupport φ ⊆ Ω →
    ∀ i : Fin 2, ⟪ofTest Ω φ h.continuous k, u i.succ⟫_ℝ + ⟪dirTest Ω φ h k i, u 0⟫_ℝ = 0}
  simp only [ofPred_forall]
  iterate 4
    apply isClosed_iInter
    intro
  apply isClosed_iInter
  intro i
  exact isClosed_eq ((continuous_const.inner (coord Ω i.succ).continuous).add
    (continuous_const.inner (coord Ω 0).continuous)) continuous_const

theorem isClosed_X (Ω : Set Plane) : IsClosed (X Ω : Set (Jet Ω)) :=
  (isClosed_H1 Ω).inter ((isClosed_solenoidal Ω).preimage (coord Ω 0).continuous)

instance (Ω : Set Plane) : CompleteSpace (H1 Ω) :=
  @IsClosed.completeSpace_coe _ _ _ _ (isClosed_H1 Ω)

instance (Ω : Set Plane) : CompleteSpace (Solenoidal Ω) :=
  @IsClosed.completeSpace_coe _ _ _ _ (isClosed_solenoidal Ω)

instance (Ω : Set Plane) : CompleteSpace (X Ω) :=
  @IsClosed.completeSpace_coe _ _ _ _ (isClosed_X Ω)

end LocalizedBoundary.Spatial
