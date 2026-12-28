module

public import Planar.SmoothReturn.Bounds

/-! # Exact time primitives on the subintervals of a force mesh -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.SmoothReturn
open scoped Topology ContDiff

abbrev Smooth (D : ℝ → Plane → Plane) := ContDiff ℝ ∞ (Function.uncurry D)

def primitive (D : ℝ → Plane → Plane) (s t : ℝ) (x : Plane) : Plane :=
  ∫ r in s..t, D r x

variable {D : ℝ → Plane → Plane} {a b s t M δ : ℝ} {x : Plane}

theorem swap_smooth (h : Smooth D) :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => D p.2 p.1) :=
  h.comp (contDiff_snd.prodMk contDiff_fst)

theorem slice (h : Smooth D) (t : ℝ) : ContDiff ℝ ∞ (D t) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem uniform {K : Set Plane} (h : Smooth D) (hK : IsCompact K) (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ r ∈ Icc a b, Through n (D r) x C :=
  section_uniform (swap_smooth h) hK isCompact_Icc n

theorem primitive_eq (D : ℝ → Plane → Plane) (hst : s ≤ t) :
    primitive D s t = fun x => ∫ r in Icc s t, D r x := by
  funext x
  rw [primitive, intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]

theorem primitive_smooth (h : Smooth D) (hst : s ≤ t) :
    ContDiff ℝ ∞ (primitive D s t) := by
  rw [primitive_eq D hst]
  exact smooth_integral isCompact_Icc (swap_smooth h)

theorem primitive_dt (h : Smooth D) (s t : ℝ) (x : Plane) :
    HasDerivAt (fun r => primitive D s r x) (D t x) t := by
  have hc : Continuous (fun r => D r x) := h.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem corrected_dt (h : Smooth D) (s : ℝ) {w : ℝ → Plane → Plane} {v : Plane}
    (hw : HasDerivAt (fun r => w r x) v t) :
    HasDerivAt (fun r => w r x - primitive D s r x) (v - D t x) t :=
  hw.sub (primitive_dt h s t x)

/-- This also allows a pre-existing velocity increment at the same node. -/
theorem reset (D : ℝ → Plane → Plane) (s t : ℝ) (w Z : Plane → Plane) :
    w - primitive D s t + (primitive D s t + Z) = (w + Z) - primitive D t t := by
  have h : primitive D t t = 0 := by ext <;> simp [primitive]
  rw [h,sub_zero,← add_assoc,sub_add_cancel]

theorem primitive_through (h : Smooth D) {n : ℕ} (hM : 0 ≤ M)
    (hD : ∀ r ∈ Icc a b, Through n (D r) x M)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) (hδ : t - s ≤ δ) :
    Through n (primitive D s t) x (δ * M) := by
  intro j hj
  rw [primitive_eq D hst]
  have hi : IntegrableOn (fun _ : ℝ => M) (Icc s t) :=
    continuous_const.integrableOn_Icc
  refine (integral_bound isCompact_Icc (swap_smooth h) hi
    (n := j) (x := x) (fun r hr => hD r ⟨ha.trans hr.1,hr.2.trans hb⟩ j hj)).trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hδ hM

end SingleControl.Theorems.Auxiliary
