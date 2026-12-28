module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FlowSobolevGroup
public import FlowAnalysis.BoundedIdentityClock
public import FlowAnalysis.RealBiotSavart
public import FlowAnalysis.LinearizedVorticityCoupling

@[expose] public section

/-!
# Constructed characteristic evolution for the actual linearized vorticity operator

The background is an actual smooth real periodic divergence-free field. Its
constructed flow, actual Biot--Savart operator, and actual multiplication by
the gradient of its curl define the transformed bounded coefficient. The
velocity mean is an additional constant coordinate, not discarded by the
inverse curl. The actual Peano--Baker series constructs a C1 characteristic
trajectory on each genuine Sobolev level.

A fixed smooth bounded clock equals time on [-2,1], which contains the return
interval [-1,0]. This provides a globally bounded coefficient while leaving
the desired characteristic equation unchanged on that interval. This file
states the evolution at each Sobolev level; joint smoothness of the
physical Eulerian representative is treated separately.
-/

noncomputable section

namespace FlowAnalysis.AutonomousVorticityEvolution

open Set RealSmoothSobolev PeriodicForwardFlow
open BoundedIdentityClock

abbrev Plane := ℝ × ℝ
abbrev State (m : ℕ) := Space m × Plane

def background (U : SmoothField) : Field := ⟨U, smooth U, periodic U⟩

def constantField : Plane →ₗ[ℝ] SmoothField where
  toFun c := ⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constant (m : ℕ) : Plane →L[ℝ] Space m :=
  ((ofSmooth m).comp constantField).toContinuousLinearMap

@[simp] theorem constant_apply (m : ℕ) (c : Plane) :
    constant m c = ofSmooth m (constantField c) := rfl

def transport (U : SmoothField) (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) : Space m →L[ℝ] Space m :=
  FlowSobolevGroup.pullback (background U) hdiv m t

/-- The genuine full coupling after transporting the scalar to and from the
background flow. Its second state coordinate is the velocity mean. -/
def rawCoefficient (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) : State m →L[ℝ] State m :=
  (-(transport U hdiv m t).comp (LinearizedVorticityCoupling.operator U m) |>.comp
    ((RealBiotSavart.sameOrder m).comp
        ((transport U hdiv m (-t)).comp (ContinuousLinearMap.fst ℝ (Space m) Plane)) +
      (constant m).comp (ContinuousLinearMap.snd ℝ (Space m) Plane))).prod 0

@[simp] theorem rawCoefficient_apply (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) (q : State m) :
    rawCoefficient U hdiv m t q =
      (-transport U hdiv m t (LinearizedVorticityCoupling.operator U m
        (RealBiotSavart.sameOrder m (transport U hdiv m (-t) q.1) + constant m q.2)), 0) := rfl

theorem rawCoefficient_strong_continuous (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (q : State m) : Continuous (fun t => rawCoefficient U hdiv m t q) := by
  have hin : Continuous (fun t => RealBiotSavart.sameOrder m
      (transport U hdiv m (-t) q.1) + constant m q.2) :=
    ((RealBiotSavart.sameOrder m).continuous.comp
      ((FlowSobolevGroup.continuous_pullback (background U) hdiv m q.1).comp
        continuous_neg)).add continuous_const
  have hmul := (LinearizedVorticityCoupling.operator U m).continuous.comp hin
  exact (FlowSobolevGroup.continuous_apply_curve (background U) hdiv m _ hmul).neg.prodMk
    continuous_const

/-- Only the time extension is modified, outside the larger interval [-2,1]. -/
def coefficient (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) : State m →L[ℝ] State m := rawCoefficient U hdiv m (clock t)

theorem coefficient_strong_continuous (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (q : State m) : Continuous (fun t => coefficient U hdiv m t q) :=
  (rawCoefficient_strong_continuous U hdiv m q).comp clock_contDiff.continuous

theorem coefficient_eq_raw (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 1) :
    coefficient U hdiv m t = rawCoefficient U hdiv m t := by
  rw [coefficient, clock_eq_self ht]

theorem exists_coefficient_bound (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖coefficient U hdiv m t‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := StrongLinearEvolution.exists_bound_on_compact
    (rawCoefficient U hdiv m) (Icc (-3 : ℝ) 3) isCompact_Icc
    (fun q => (rawCoefficient_strong_continuous U hdiv m q).continuousOn)
  exact ⟨C, hC, fun t => hb (clock t) (clock_mem_Icc t)⟩

def bound (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (m : ℕ) : ℝ :=
  (exists_coefficient_bound U hdiv m).choose

theorem bound_nonneg (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (m : ℕ) :
    0 ≤ bound U hdiv m := (exists_coefficient_bound U hdiv m).choose_spec.1

theorem coefficient_norm_le (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (m : ℕ) (t : ℝ) :
    ‖coefficient U hdiv m t‖ ≤ bound U hdiv m :=
  (exists_coefficient_bound U hdiv m).choose_spec.2 t

/-- This is the constructed iterated-integral series, not a chosen PDE solution. -/
def state (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) : State m :=
  LinearEvolution.solution (coefficient U hdiv m) (w₀, c) t

@[simp] theorem state_initial (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) : state U hdiv m w₀ c 0 = (w₀, c) :=
  LinearEvolution.solution_initial _ _

theorem state_hasDerivAt (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) :
    HasDerivAt (state U hdiv m w₀ c)
      (coefficient U hdiv m t (state U hdiv m w₀ c t)) t :=
  StrongLinearEvolution.solution_hasDerivAt _ (coefficient_strong_continuous U hdiv m)
    (bound U hdiv m) (bound_nonneg U hdiv m) (coefficient_norm_le U hdiv m) _ t

theorem state_contDiff_one (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) : ContDiff ℝ 1 (state U hdiv m w₀ c) :=
  StrongLinearEvolution.solution_contDiff_one _ (coefficient_strong_continuous U hdiv m)
    (bound U hdiv m) (bound_nonneg U hdiv m) (coefficient_norm_le U hdiv m) _

/-- The missing zero mode is transported as a constant physical mean. -/
theorem mean_coordinate (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) : (state U hdiv m w₀ c t).2 = c := by
  have hd (r : ℝ) : HasDerivAt (fun s => (state U hdiv m w₀ c s).2) 0 r :=
    (state_hasDerivAt U hdiv m w₀ c r).snd
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simpa only [state_initial] using he

def lagrangian (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) : Space m := (state U hdiv m w₀ c t).1

@[simp] theorem lagrangian_initial (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) : lagrangian U hdiv m w₀ c 0 = w₀ := by
  simp only [lagrangian, state_initial]

theorem lagrangian_contDiff_one (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) : ContDiff ℝ 1 (lagrangian U hdiv m w₀ c) :=
  (state_contDiff_one U hdiv m w₀ c).fst

/-- The actual characteristic equation, with both the nonlocal inverse curl
and the constant velocity mean present. -/
theorem lagrangian_hasDerivAt (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 1) :
    HasDerivAt (lagrangian U hdiv m w₀ c)
      (-transport U hdiv m t (LinearizedVorticityCoupling.operator U m
        (RealBiotSavart.sameOrder m (transport U hdiv m (-t)
          (lagrangian U hdiv m w₀ c t)) + constant m c))) t := by
  have hd := (state_hasDerivAt U hdiv m w₀ c t).fst
  rw [coefficient_eq_raw U hdiv m ht, rawCoefficient_apply, mean_coordinate] at hd
  exact hd

theorem state_norm_le (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) :
    ‖state U hdiv m w₀ c t‖ ≤ Real.exp (bound U hdiv m * |t|) * max ‖w₀‖ ‖c‖ :=
  LinearEvolution.solution_norm_le _ (bound U hdiv m) (bound_nonneg U hdiv m)
    (coefficient_norm_le U hdiv m) _ t

theorem lagrangian_norm_le (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) :
    ‖lagrangian U hdiv m w₀ c t‖ ≤
      Real.exp (bound U hdiv m * |t|) * max ‖w₀‖ ‖c‖ :=
  (norm_fst_le (state U hdiv m w₀ c t)).trans (state_norm_le U hdiv m w₀ c t)

end FlowAnalysis.AutonomousVorticityEvolution
