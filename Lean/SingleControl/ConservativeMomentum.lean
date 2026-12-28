module
public import SingleControl.ConservativeTested

/-! # Conservative momentum equation including the physical pressure -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
local notation "μ" => volume.restrict Ω

open Planar.ArcControl Wall
variable {T ν : ℝ} {U B G F : ℝ → H Ω} {p : TimeTest T →L[ℝ] Scalar Ω}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)

/-- Distributional momentum with stress u ⊗ u. The force includes any
interior controls. The viscous term uses Δu = J ∇ curl u. -/
def MomentumWithPressure (ν T : ℝ) (U G F : ℝ → H Ω)
    (p : TimeTest T →L[ℝ] Scalar Ω) : Prop :=
  ∀ χ, (∫ x in Ω, p χ x) = 0 ∧
    ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∃ (V : H Ω) (d : Scalar Ω), (⇑V =ᵐ[μ] φ) ∧ (⇑d =ᵐ[μ] divergence φ) ∧
    let r := fun t => deriv χ t * ⟪V,U t⟫_ℝ + χ t *
      (⟪V,F t⟫_ℝ + ν * ⟪V,turnField Ω (G t)⟫_ℝ + stressPair (U t) (U t) φ)
    Integrable r (volume.restrict (Ioo 0 T)) ∧ ⟪d,p χ⟫_ℝ + (∫ t in Ioo 0 T, r t) = 0

theorem conservative (dom : Domain Ω Γ)
    (hp : Physical dom T U (fun t => B t - ν • G t + turnField Ω (F t)) p)
    {u : ℝ → H1 Ω} {z : ℝ → Scalar Ω}
    (hv : ∀ t ∈ Ioo 0 T, (u t).val 0 = U t)
    (hw : ∀ t ∈ Ioo 0 T, IsCurl (u t) (z t))
    (hu : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (u t).val 1 x 0 + (u t).val 2 x 1 = 0)
    (hb : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, B t x = z t x • U t x) :
    MomentumWithPressure ν T U G F p := by
  intro χ
  obtain ⟨_,_,_,hm⟩ := hp.2.2
  refine ⟨(hm χ).1,?_⟩
  intro φ hφ hk hs
  have hc : Continuous (divergence φ) := by
    have hf := hφ.continuous_fderiv (by simp)
    unfold divergence
    fun_prop
  have hl : MemLp (divergence φ) 2 μ :=
    hc.continuousOn.memLp_of_subset_isCompact dom.bounded.isCompact_closure
      dom.isOpen.measurableSet subset_closure
  let V := ofTest Ω φ hφ.continuous hk
  let d := hl.toLp _
  have he : ⇑V =ᵐ[μ] φ := (hφ.continuous.memLp_of_hasCompactSupport
    (p := 2) hk).coeFn_toLp
  have hd : ⇑d =ᵐ[μ] divergence φ := hl.coeFn_toLp
  refine ⟨V,d,he,hd,tested dom hp hφ hk hs he hd
    (fun t => ⟪V,F t⟫_ℝ + ν * ⟪V,turnField Ω (G t)⟫_ℝ + stressPair (U t) (U t) φ) ?_ χ⟩
  filter_upwards [hb,ae_restrict_mem measurableSet_Ioo] with t ht hs'
  intro w hW
  rw [← hv _ hs'] at ht hW
  have h := LocalizedBoundary.Conservative.stress_test dom.isOpen (u t) hφ hk hs
    (hu t hs') (hw t hs') ht hW he hd
  rw [hv _ hs'] at h
  have hj : ⟪V,turnField Ω (turnField Ω (F t))⟫_ℝ = -⟪V,F t⟫_ℝ := by
    rw [pairing_turnField,turnField_inner,real_inner_comm]
  rw [map_add,map_sub,map_smul,inner_add_right,inner_sub_right,real_inner_smul_right,hj,← h]
  ring

theorem motion_momentum (dom : Domain Ω Γ) {c : Arcs Ω Γ} {ρ : Densities c}
    {φ α : ℝ → ℝ} (m : Motion ρ φ ν T F α) (hf : MemLp F 2 τ) :
    ∃ p, MomentumWithPressure ν T m.U m.vortGradient F p := by
  obtain ⟨B,hB,p,hp⟩ := motion_pressure dom m hf
  exact ⟨p,conservative (B := B) dom hp
    (fun t ht => m.value t (Ioo_subset_Ioc_self ht))
    (fun t ht => m.curl t (Ioo_subset_Ioc_self ht))
    (fun _ ht => m.divergence_free dom (Ioo_subset_Ioc_self ht)) hB.product⟩

end SingleControl.Pressure

