module
public import SingleControl.ConePhysicalEndpoint

/-! # Intrinsic harmonic lift of the single normal profile -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000
open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {ν T s : ℝ} {F : ℝ → H Ω} {α φ : ℝ → ℝ} {Y Y' : H Ω}
  {d : Chart Ω (frontier Ω)}

/-- Harmonic extension of the prescribed normal profile. The
arclength Green formula includes both the inlet and the outlet. -/
structure ProfileLift (p : Densities c) (Y : H Ω) : Prop where
  smooth : ∃ u : Plane → Vec, ContDiff ℝ ∞ u ∧ ⇑Y =ᵐ[volume.restrict Ω] u
  curl : ∃ j : H1 Ω, j.val 0 = Y ∧ curlJet Ω j.val = 0
  normal : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, ⟪Spatial.gradient ψ x,Y x⟫_ℝ) =
      ∫ y in Planar.ArcControl.region c, ψ (c.ξ y) * (p.v y - p.u y)

theorem ProfileLift.unique (a : ProfileLift p Y) (b : ProfileLift p Y') (h : Domain Ω Γ) :
    Y = Y' := by
  have hs : Y-Y' ∈ Solenoidal Ω := by
    intro ψ hψ hk
    change ⟪gradTest Ω ψ hψ hk,Y-Y'⟫_ℝ = 0
    rw [inner_sub_right,gradTest,inner_ofTest,inner_ofTest,a.normal ψ hψ hk,b.normal ψ hψ hk,sub_self]
  obtain ⟨u,hu,hc⟩ := a.curl
  obtain ⟨v,hv,hd⟩ := b.curl
  let z : X Ω := ⟨(u-v).val,(u-v).property,show u.val 0 - v.val 0 ∈ Solenoidal Ω by
    rw [hu,hv]; exact hs⟩
  have hz : Spatial.curl Ω z = 0 := by
    change curlJet Ω (u.val-v.val) = 0
    rw [map_sub,hc,hd,sub_zero]
  have he : z = 0 := h.curl_bijective.1 (hz.trans (map_zero _).symm)
  rw [← hu,← hv,← sub_eq_zero]
  change val Ω z = 0
  rw [he,map_zero]

theorem profile_lift (p : Densities c) (hφ : SingleControl.Inlet.Trace c φ)
    (hne : ∃ y, φ y ≠ 0) (hd : c.Aligned d)
    {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
    (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w) :
    ProfileLift p (@oneLift (Wall.pair p hφ hne) _ d w j) := by
  let pa : GatePair := Wall.pair p hφ hne
  refine ⟨lift_smooth j,⟨(2/3:ℝ) • j.velocity.second,rfl,?_⟩,?_⟩
  · change curlJet Ω ((2/3:ℝ) • j.velocity.second.val) = 0
    rw [map_smul,j.velocity.curl_second,smul_zero]
  intro ψ hψ hk
  rw [← inner_ofTest Ω (Spatial.gradient ψ) (continuous_gradient hψ) (compact_gradient hk)]
  change ⟪gradTest Ω ψ hψ hk,(2/3:ℝ) • j.velocity.second.val 0⟫_ℝ = _
  rw [real_inner_smul_right,j.velocity.normal_second.pair ψ hψ hk,fluxPair,← integral_const_mul]
  refine Eq.trans ?_ ((p.normal_integral hd 1 0 hψ.continuous).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    simp only [zero_smul,one_smul,add_zero,zero_add]
    change 2/3 * (ψ (d.ξ y) * (3/2 * (@GatePair.g p.gates y - @GatePair.f p.gates y))) =
      ψ (d.ξ y) * (@GatePair.g p.gates y - @GatePair.f p.gates y)
    ring
  simp [Planar.Wall.q₀]
end SingleControl.Cone.Rough
