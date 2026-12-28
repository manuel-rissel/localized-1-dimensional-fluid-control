module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.HalfDivergence
public import Boundary.HarmonicPair
public import Boundary.VectorEquiv

/-!
# The flux pairing for a stream

The rotated gradient has zero divergence, so the divergence of its
product with a scalar test is the velocity paired with the test gradient.
-/
@[expose] public section
namespace LocalizedBoundary.Green
open Spatial Set MeasureTheory
open scoped InnerProductSpace ContDiff

theorem flux_density (s : Switched.Stream) {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (x : Plane) : div (fun z => q z • Extension.field s.ψ z) x =
      ⟪gradient q x, vector (Extension.field s.ψ x)⟫_ℝ := by
  have hd := ((Extension.field_smooth s.smooth).differentiable (by simp) x).hasFDerivAt
  have hz := Extension.field_div s.smooth x
  unfold FlowAnalysis.PhysicalStress.divergence FlowAnalysis.PhysicalStress.directional at hz
  rw [hd.fst.fderiv,hd.snd.fderiv] at hz
  change (fderiv ℝ (Extension.field s.ψ) x (1,0)).1 +
    (fderiv ℝ (Extension.field s.ψ) x (0,1)).2 = 0 at hz
  have he := ((hq.differentiable (by simp) x).hasFDerivAt.smul hd).fderiv
  change div (q • Extension.field s.ψ) x = _
  rw [div,he]
  simp [PiLp.inner_apply, Fin.sum_univ_two, vector]
  linear_combination q x * hz

theorem density_integrable (s : Switched.Stream) {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (hk : HasCompactSupport q) :
    Integrable (fun x => ⟪gradient q x, vector (Extension.field s.ψ x)⟫_ℝ) := by
  have h : Continuous (fun x => vector (Extension.field s.ψ x)) :=
    vectorEquiv.continuous.comp (Extension.field_smooth s.smooth).continuous
  apply ((continuous_gradient hq).inner h).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport (gradient q))
    (compact_gradient hk)
  intro x hx
  by_contra hy
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hy])

end LocalizedBoundary.Green
