module

public import Planar.FreeControl.Family
public import Boundary.ThinVelocity
public import Boundary.StreamJet

/-! # Sampling continuous data on the closed domain -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

def region (_dom : Domain Ω Γ) : Set Plane := closure Ω

instance compact_region (dom : Domain Ω Γ) : CompactSpace (region dom) :=
  isCompact_iff_compactSpace.mp dom.bounded.isCompact_closure

theorem finite (dom : Domain Ω Γ) : IsFiniteMeasure μΩ :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne

def point (dom : Domain Ω Γ) {x : Plane} (hx : x ∈ Ω) : region dom :=
  ⟨x,subset_closure hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict continuous data on the closed fluid region to its
Lebesgue classes. The same construction works for 2 and ∞. -/
theorem sample_exists (dom : Domain Ω Γ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ S : C(region dom,E) →L[ℝ] Lp E p μΩ, ∀ f, ∀ᵐ x ∂μΩ, ∀ hx : x ∈ Ω,
      S f x = f (point dom hx) := by
  let := finite dom
  classical
  let g (f : C(region dom,E)) (x : Plane) := if hx : x ∈ Ω then f (point dom hx) else 0
  have hc (f : C(region dom,E)) : ContinuousOn (g f) Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : Continuous (fun x : Ω => point dom x.property) := continuous_subtype_val.subtype_mk _
    exact (f.continuous.comp h).congr fun x => by
      change f (point dom x.property) = g f x
      simp only [g,dite_eq_left x.property]
  have hb (f : C(region dom,E)) : ∀ᵐ x ∂μΩ, ‖g f x‖ ≤ ‖f‖ := by
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
    rw [show g f x = _ from dite_eq_left hx]
    exact f.norm_coe_le_norm _
  have hm (f : C(region dom,E)) : MemLp (g f) p μΩ :=
    MemLp.of_bound ((hc f).aestronglyMeasurable dom.isOpen.measurableSet) _ (hb f)
  let A (f : C(region dom,E)) := (hm f).toLp (g f)
  have ha (f : C(region dom,E)) : ∀ᵐ x ∂μΩ, ∀ hx : x ∈ Ω, A f x = f (point dom hx) := by
    filter_upwards [(hm f).coeFn_toLp] with x hx h using hx.trans (dite_eq_left h)
  let L : C(region dom,E) →ₗ[ℝ] Lp E p μΩ := {
    toFun := A
    map_add' := by
      intro f f'
      apply Lp.ext
      filter_upwards [ha f,ha f',ha (f+f'),Lp.coeFn_add (A f) (A f'),
        ae_restrict_mem dom.isOpen.measurableSet] with x hx hy hz he hm
      rw [he,Pi.add_apply,hx hm,hy hm,hz hm]
      rfl
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [ha f,ha (c • f),Lp.coeFn_smul c (A f),
        ae_restrict_mem dom.isOpen.measurableSet] with x hx hy he hm
      rw [RingHom.id_apply,he,Pi.smul_apply,hx hm,hy hm]
      rfl }
  refine ⟨L.mkContinuous ((measureUnivNNReal μΩ : ℝ) ^ p.toReal⁻¹) ?_,ha⟩
  intro f
  apply Lp.norm_le_of_ae_bound (norm_nonneg f)
  filter_upwards [ha f,ae_restrict_mem dom.isOpen.measurableSet] with x hx h
  rw [show L f = A f from rfl,hx h]
  exact f.norm_coe_le_norm _

def sample (dom : Domain Ω Γ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(region dom,E) →L[ℝ] Lp E p μΩ := (sample_exists dom p).choose

theorem sample_ae (dom : Domain Ω Γ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(region dom,E)) :
    ∀ᵐ x ∂μΩ, ∀ hx : x ∈ Ω, sample dom p f x = f (point dom hx) :=
  (sample_exists dom p).choose_spec f

end Planar.WallData
