module
public import SingleControl.PressureKinetic
public import SingleControl.PressureNormalize

/-! # Mean-zero physical pressure as an L²-valued distribution in time -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

open Planar.ArcControl Wall
variable {T ν : ℝ} {U A F : ℝ → H Ω} {u : ℝ → H1 Ω}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)
local notation "μ" => volume.restrict Ω

/-- For every time test the gradient of p + |u|²/2 equals
F − ∂ₜu + ν J ∇ω − ω J u in the spatial weak sense. The constant
in the spatial representative has no effect on the gradient. -/
def Physical (dom : Domain Ω Γ) (T : ℝ) (U A : ℝ → H Ω)
    (p : TimeTest T →L[ℝ] Scalar Ω) : Prop :=
  ContinuousOn U (Icc 0 T) ∧
  LocallyIntegrableOn A (interval T) (volume.restrict (Ioo (0:ℝ) T)) ∧
  ∃ W : ℝ → Scalar Ω, Integrable W (volume.restrict (Ioo (0:ℝ) T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), ⇑(W t) =ᵐ[volume.restrict Ω] fun x => ‖U t x‖^2) ∧
    ∀ χ, (∫ x in Ω, p χ x) = 0 ∧
      ∃ (v : H¹(region Ω)) (c : ℝ),
        (⇑(p χ) =ᵐ[volume.restrict Ω] fun x => planeScalar dom.isOpen v x -
          (1/2:ℝ) * (∫ t in Ioo 0 T, χ t • W t : Scalar Ω) x - c) ∧
        pull dom.isOpen (∇ v) = (∫ t in Ioo 0 T, deriv χ t • U t) -
          turnField Ω (∫ t in Ioo 0 T, χ t • A t)

theorem physical_of_total (dom : Domain Ω Γ) (hu : MemLp u 2 τ)
    (hv : ∀ t ∈ Ioc 0 T, (u t).val 0 = U t)
    (hcU : ContinuousOn U (Icc 0 T)) (hA : LocallyIntegrableOn A (interval T) τ)
    {P : TimeTest T →L[ℝ] H¹(region Ω)} (hP : Total dom T U A P) :
    ∃ p, Physical dom T U A p := by
  obtain ⟨W,hW,hv'⟩ := speed_square dom hu hv
  obtain ⟨B,hB⟩ := normalize dom
  let S := (planeScalar dom.isOpen).comp P
  let K := regular T W
  let C := S - (1/2:ℝ) • K
  refine ⟨B.comp C,hcU,hA,W,hW,hv',fun χ => ⟨(hB (C χ)).1,?_⟩⟩
  obtain ⟨c,hc⟩ := (hB (C χ)).2
  refine ⟨P χ,c,?_,(hP χ).2⟩
  have hk : K χ = ∫ t in Ioo 0 T, χ t • W t :=
    regular_apply (hW.integrableOn.locallyIntegrableOn) χ
  rw [← hk]
  refine hc.trans ?_
  filter_upwards [Lp.coeFn_sub (S χ) ((1/2:ℝ) • K χ),
    Lp.coeFn_smul (1/2:ℝ) (K χ)] with x h₁ h₂
  change (S χ - (1/2:ℝ) • K χ : Scalar Ω) x - c = _
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul]
  rfl

theorem motion_pressure (dom : Domain Ω Γ) {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ}
    (m : Motion p φ ν T F α) (hf : MemLp F 2 τ) :
    ∃ B, m.Transport B ∧ ∃ p, Physical dom T m.U (m.totalFlux B) p := by
  obtain ⟨B,hB⟩ := m.transport dom
  obtain ⟨P,hP⟩ := motion_total dom m hf hB
  exact ⟨B,hB,physical_of_total dom m.energy m.value m.continuous
    (local_time (fun _ ha => m.totalFlux_memLp hB hf ha)) hP⟩

open Planar.WallData

theorem controlled_pressure (dom : Domain Ω Γ) {N φ : ℝ → Plane → ℝ}
    {z₀ : Scalar Ω} {z : ℝ → Scalar Ω} {W : ℝ → H Ω}
    (r : Solution dom ν T F N φ z₀ z W u) :
    ∃ B : ℝ → H Ω,
      (∀ᵐ t ∂τ, ∀ᵐ x ∂μ, B t x = z t x • (u t).val 0 x) ∧
      ∃ p, Physical dom T (fun t => (u t).val 0)
        (fun t => B t - ν • W t + turnField Ω (F t)) p := by
  obtain ⟨B,hB,hb,hw⟩ := r.transport
  have hu := (DriftCompare.value Ω).continuous.comp_continuousOn r.velocity
  obtain ⟨P,hP⟩ := controlled_total dom hu (fun _ _ => rfl) r.curl hb hw
  have hm : MemLp u 2 τ :=
    r.velocity.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  refine ⟨B,ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hB,?_⟩
  exact physical_of_total dom hm (fun _ _ => rfl) hu
    (local_time (fun _ ha => hb.mono_measure
      (Measure.restrict_mono_set _ (Icc_subset_Icc_left ha.le)))) hP

end SingleControl.Pressure

