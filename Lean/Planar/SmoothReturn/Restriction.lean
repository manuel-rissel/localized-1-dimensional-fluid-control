module

public import Planar.SmoothReturn.Sections

/-! # Smooth parameter dependence after restriction to the vorticity space -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E F V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set V} {f : E × V → F}

open Passage
local notation "μ" => volume.restrict Ω

/-- Restriction to the open domain, viewed as an L² class. -/
def extend (u : C(↥(closure Ω),ℝ)) (x : Plane) : ℝ := by
  classical
  exact if h : x ∈ closure Ω then u ⟨x,h⟩ else 0

theorem extend_on (u : C(↥(closure Ω),ℝ)) (x : Plane) (hx : x ∈ closure Ω) :
    extend u x = u ⟨x,hx⟩ := by simp [extend,hx]

theorem extend_mem (dom : Domain Ω Γ) (u : C(↥(closure Ω),ℝ)) : MemLp (extend u) 2 μ := by
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp dom.bounded.isCompact_closure
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hc : ContinuousOn (extend u) (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (closure Ω).domRestrict (extend u) = u := funext fun x => extend_on u _ x.property
    rw [he]
    exact u.continuous
  refine MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable dom.isOpen.measurableSet)
    ‖u‖ ?_
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  rw [extend_on u x (subset_closure hx)]
  exact u.norm_coe_le_norm _

def restrictL (dom : Domain Ω Γ) : C(↥(closure Ω),ℝ) →ₗ[ℝ] Scalar Ω where
  toFun u := (extend_mem dom u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine ((extend_mem dom _).coeFn_toLp).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(extend_mem dom u).coeFn_toLp,(extend_mem dom v).coeFn_toLp,
      ae_restrict_mem dom.isOpen.measurableSet] with x hu hv hx
    simp [hu,hv,extend_on _ x (subset_closure hx)]
  map_smul' a u := by
    apply Lp.ext
    refine ((extend_mem dom _).coeFn_toLp).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul a _).symm
    filter_upwards [(extend_mem dom u).coeFn_toLp,
      ae_restrict_mem dom.isOpen.measurableSet] with x hu hx
    simp [hu,extend_on _ x (subset_closure hx)]

def restrictCLM (dom : Domain Ω Γ) [CompactSpace (closure Ω)] :
    C(↥(closure Ω),ℝ) →L[ℝ] Scalar Ω := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  let B := (measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal 2)⁻¹
  have hb : ∀ u, ‖restrictL dom u‖ ≤ B * ‖u‖ := by
    intro u
    apply Lp.norm_le_of_ae_bound (norm_nonneg u)
    filter_upwards [(extend_mem dom u).coeFn_toLp,ae_restrict_mem dom.isOpen.measurableSet]
      with x hx hy
    change ‖(extend_mem dom u).toLp _ x‖ ≤ _
    rw [hx,extend_on _ _ (subset_closure hy)]
    exact u.norm_coe_le_norm _
  exact (restrictL dom).mkContinuous B hb

theorem restricted (dom : Domain Ω Γ) [CompactSpace (closure Ω)]
    {p : Plane → ℝ} (hp : Continuous p) :
    restrictCLM dom ⟨fun x => p x,hp.comp continuous_subtype_val⟩ = value dom hp := by
  apply Lp.ext
  refine ((extend_mem dom _).coeFn_toLp).trans (EventuallyEq.trans ?_ (value_ae dom hp).symm)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  exact extend_on _ x (subset_closure hx)

theorem smooth_value (dom : Domain Ω Γ) {f : E × Plane → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : E => value dom (p := fun y => f (x,y))
      (h.continuous.comp (continuous_const.prodMk continuous_id))) := by
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp dom.bounded.isCompact_closure
  have he := (restrictCLM dom).contDiff.comp (section_smooth (closure Ω) h)
  convert he using 1
  funext x
  exact (restricted dom (p := fun y => f (x,y))
    (h.continuous.comp (continuous_const.prodMk continuous_id))).symm

end Planar.Interior.SmoothReturn
