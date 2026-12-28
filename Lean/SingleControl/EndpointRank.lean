module
public import ControlFoundations.Projection
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith

/-! # Full rank from a continuous family of controls

Smooth the family as a map of the finite-dimensional observation parameter.
The dimension in Sard's lemma then equals the number of observations.
This avoids a dimension restriction on the space of admissible controls,
which need not be complete in its norm.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Retraction used solely to extend the parameter family off the ball. -/
private theorem retract_unit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ r : C(E, closedBall (0 : E) 1), ∀ y : closedBall (0 : E) 1, r y = y := by
  let m := fun y : E => max 1 ‖y‖
  have hp (y : E) : 0 < m y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : Continuous m := continuous_const.max continuous_norm
  have h (y : E) : (m y)⁻¹ • y ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hp y)).le,
      inv_mul_le_iff₀ (hp y), mul_one]
    exact le_max_right _ _
  refine ⟨⟨fun y => ⟨_, h y⟩, ((hc.inv₀ (fun y => (hp y).ne')).smul continuous_id).subtype_mk h⟩, ?_⟩
  intro y
  have hy : ‖(y:E)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using y.property
  apply Subtype.ext
  change (m y)⁻¹ • (y:E) = y
  simp [m, max_eq_left hy]

/-- Smoothing in the parameter preserves the observation error, up to
any prescribed strict margin. Compactness is used on the family graph. -/
theorem smooth_family {P : A → E} (hP : Continuous P)
    (f : C(closedBall (0 : E) 1, A))
    (hf : ∀ y : closedBall (0 : E) 1, ‖(y:E) - P (f y)‖ < 1/2) :
    ∃ g : E → A, ContDiff ℝ ∞ g ∧
      ∀ y : closedBall (0 : E) 1, ‖(y:E) - P (g y)‖ < 1/2 := by
  let graph := fun y : closedBall (0 : E) 1 => ((y:E), f y)
  have hk : IsCompact (range graph) :=
    isCompact_range (continuous_subtype_val.prodMk f.continuous)
  have ho : IsOpen {p : E × A | ‖p.1 - P p.2‖ < 1/2} :=
    isOpen_lt (continuous_fst.sub (hP.comp continuous_snd)).norm continuous_const
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open ho (range_subset_iff.mpr hf)
  obtain ⟨r,hr⟩ := retract_unit E
  obtain ⟨g,hg,hclose,_⟩ := (f.continuous.comp r.continuous).exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ)
  refine ⟨g,hg,fun y => hsub (show ((y:E),g y) ∈ thickening δ (range graph) from ?_)⟩
  refine mem_thickening_iff.mpr ⟨graph y,mem_range_self _,?_⟩
  have hy := hclose (y:E)
  rw [Function.comp_apply,hr] at hy
  simp only [graph, Prod.dist_eq, dist_self, max_lt_iff]
  exact ⟨hδ,hy⟩

/-- Brouwer turns a small uniform error into an open set in the range. -/
theorem covers_ball {F : E → E} (hc : Continuous F)
    (h : ∀ y : closedBall (0 : E) 1, ‖(y:E) - F y‖ < 1/2) :
    ball (0 : E) (1/2) ⊆ F '' univ := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  let D : C(closedBall (0 : E) 1,E) :=
    ⟨fun y => F y - z, (hc.comp continuous_subtype_val).sub continuous_const⟩
  have hd (y : closedBall (0 : E) 1) : ‖(y:E) - D y‖ ≤ 1 := by
    change ‖(y:E) - (F y - z)‖ ≤ 1
    rw [← sub_add]
    exact (norm_add_le _ _).trans (by linarith [h y])
  obtain ⟨y,hy⟩ := ControlFoundations.Projection.zero_of_close_to_id zero_le_one D hd
  exact ⟨y,mem_univ _,sub_eq_zero.mp hy⟩

/-- A continuous approximate right inverse on the unit ball suffices.
The witness D is the derivative of a smooth family at one parameter. -/
theorem full_rank {P : A → E} (hP : Differentiable ℝ P)
    (f : C(closedBall (0 : E) 1, A))
    (hf : ∀ y : closedBall (0 : E) 1, ‖(y:E) - P (f y)‖ < 1/2) :
    ∃ (x : A) (D : E →L[ℝ] A), ((fderiv ℝ P x).comp D).det ≠ 0 := by
  obtain ⟨g,hg,hclose⟩ := smooth_family hP.continuous f hf
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hcov := covers_ball (hP.continuous.comp hg.continuous) hclose
  have hd (y : E) : HasFDerivAt (P ∘ g) ((fderiv ℝ P (g y)).comp (fderiv ℝ g y)) y :=
    (hP (g y)).hasFDerivAt.comp y (hg.differentiable (by simp) y).hasFDerivAt
  by_contra! h
  have hz := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun y (_ : y ∈ univ) => (hd y).hasFDerivWithinAt) (fun y _ => h _ _)
  exact (measure_ball_pos μ (0:E) (by norm_num : (0:ℝ) < 1/2)).ne'
    (measure_mono_null hcov hz)

end SingleControl.EndpointRank
