module

public import Planar.WallData.Sampler

/-! # Continuous multiplier families for the boundary reduction -/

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

abbrev ScalarMap (dom : Domain Ω Γ) := C(region dom,ℝ)
abbrev VectorMap (dom : Domain Ω Γ) := C(region dom,Vec)

theorem sample_bound (dom : Domain Ω Γ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : C(region dom,E)) :
    ∀ᵐ x ∂μΩ, ‖sample dom 2 f x‖ ≤ ‖f‖ := by
  filter_upwards [sample_ae dom 2 f,ae_restrict_mem dom.isOpen.measurableSet] with x he hx
  rw [he hx]
  exact f.norm_coe_le_norm _

/-- The thin-layer estimate also controls the inverse curl of arbitrary
bounded data. Take zero thickness and bound the entire remainder. -/
theorem biot_bound (dom : Domain Ω Γ) :
    ∃ C : ℝ, ∀ f : ScalarMap dom, ∀ᵐ x ∂μΩ,
      ‖curlVelocity dom (sample dom 2 f) x‖ ≤ C * ‖f‖ := by
  obtain ⟨C,_,hb⟩ := dom.thin_velocity
  refine ⟨C,fun f => ?_⟩
  have h : ∀ᵐ x ∂μΩ, |sample dom 2 f x| ≤ ‖f‖ := sample_bound dom f
  simpa only [mul_zero,zero_add] using
    hb 0 ‖f‖ ‖f‖ le_rfl (norm_nonneg _) (norm_nonneg _) (sample dom 2 f) h
      (h.mono fun _ hx _ => hx)

theorem biot_infty (dom : Domain Ω Γ) :
    ∃ K : ScalarMap dom →L[ℝ] Lp Vec ⊤ μΩ, ∀ f,
      ⇑(K f) =ᵐ[μΩ] curlVelocity dom (sample dom 2 f) := by
  let := finite dom
  obtain ⟨C,hC⟩ := biot_bound dom
  let A := (curlVelocity dom).comp (sample dom 2)
  have hm (f : ScalarMap dom) : MemLp ⇑(A f) ⊤ μΩ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) _ (hC f)
  let B (f : ScalarMap dom) := (hm f).toLp (A f)
  have he (f : ScalarMap dom) : ⇑(B f) =ᵐ[μΩ] A f := (hm f).coeFn_toLp
  let L : ScalarMap dom →ₗ[ℝ] Lp Vec ⊤ μΩ := {
    toFun := B
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [he f,he g,he (f+g), Lp.coeFn_add (A f) (A g), Lp.coeFn_add (B f) (B g)]
        with x hf hg hh ha hb
      rw [hh,map_add,ha,hb,Pi.add_apply,Pi.add_apply,hf,hg]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [he f,he (c • f), Lp.coeFn_smul c (A f), Lp.coeFn_smul c (B f)]
        with x hf hh ha hb
      rw [RingHom.id_apply,hh,map_smul,ha,hb,Pi.smul_apply,Pi.smul_apply,hf] }
  refine ⟨L.mkContinuous |C| ?_,he⟩
  intro f
  have hb : ∀ᵐ x ∂μΩ, ‖L f x‖ ≤ |C| * ‖f‖ := by
    filter_upwards [he f,hC f] with x hx h
    rw [show L f = B f from rfl,hx]
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  simpa using Lp.norm_le_of_ae_bound (by positivity) hb

def mulScalar (dom : Domain Ω Γ) : ScalarMap dom →L[ℝ] (H Ω →L[ℝ] H Ω) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec →L[ℝ] Vec).holderL μΩ ⊤ 2 2).comp
    (sample dom ⊤)

def mulVec (Ω : Set Plane) : Lp Vec ⊤ (volume.restrict Ω) →L[ℝ] (Scalar Ω →L[ℝ] H Ω) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec →L[ℝ] Vec).flip.holderL
    (volume.restrict Ω) ⊤ 2 2

theorem mulScalar_ae (dom : Domain Ω Γ) (f : ScalarMap dom) (v : H Ω) :
    ∀ᵐ x ∂μΩ, mulScalar dom f v x = sample dom 2 f x • v x := by
  let L : ℝ →L[ℝ] Vec →L[ℝ] Vec := ContinuousLinearMap.lsmul ℝ ℝ
  filter_upwards [L.coeFn_holder (r := 2) (sample dom ⊤ f) v,sample_ae dom ⊤ f,
    sample_ae dom 2 f,ae_restrict_mem dom.isOpen.measurableSet] with x h h₁ h₂ hx
  exact h.trans (by rw [h₁ hx,h₂ hx]; rfl)

theorem mulVec_ae (v : Lp Vec ⊤ μΩ) (z : Scalar Ω) :
    ∀ᵐ x ∂μΩ, mulVec Ω v z x = z x • v x :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec →L[ℝ] Vec).flip.coeFn_holder (r := 2) v z

end Planar.WallData
