module
public import Boundary.FiniteCurl
public import Boundary.CurlEnergy
public import Boundary.CurlIncrement

/-!
# Testing the finite velocity system with the rotated vorticity gradient

The scalar increments follow from the velocity equation for the retained
modes. Since the curl has exactly those modes, the chain rule applies
before passage to a limit. The estimate contains no derivative of the force.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace ModeSystem
variable {h : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {s : Finset m.ι} (A : ModeSystem h m l ν s) (x : X Ω) (F : ℝ → H Ω)
  (p : (A.system.projected A.j (val Ω x) F).EnergySolution T)

set_option maxHeartbeats 1000000 in
theorem enstrophy_identity
    (ha : MemLp (fun t => curlFlux ν (A.jet (p.u t)) (A.gradCurl (p.u t)) (F t)) 2 τ)
    (hg : MemLp (fun t => A.gradCurl (p.u t)) 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖curl Ω (A.jet (p.u t))‖^2 - ‖curl Ω (A.jet (p.u 0))‖^2 =
      2 * ∫ r in (0:ℝ)..t, ⟪A.gradCurl (p.u r),
        curlFlux ν (A.jet (p.u r)) (A.gradCurl (p.u r)) (F r)⟫_ℝ := by
  let u := fun r => A.jet (p.u r)
  let G := fun r => A.gradCurl (p.u r)
  let P := fun r => curlFlux ν (u r) (G r) (F r)
  have hz : ContinuousOn (fun r => curl Ω (u r)) (Icc 0 T) :=
    ((curl Ω).continuous.comp A.jet.continuous).comp_continuousOn p.continuous
  have hd : ∀ᵐ r ∂τ, DirichletGraph (curl Ω (u r)) (G r) :=
    Eventually.of_forall fun r => A.curl_graph _
  have hq (i : m.ι) (hi : i ∈ s) (r : ℝ) (hr : r ∈ Icc 0 T) :
      ⟪m.e i,curl Ω (u r)⟫_ℝ = ⟪m.e i,curl Ω x⟫_ℝ +
        ∫ y in (0:ℝ)..r, ⟪m.G i,P y⟫_ℝ :=
    h.curl_increment m l ν u F G x hd i _ r hr (A.projected_velocity x F p i hi r hr)
  refine chain_of_increments (A := P) (G := G) hz ha hg ?_ ht
  filter_upwards with r
  intro b hb
  have hi : IntervalIntegrable P volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
      ((ha.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2)))
  have he := A.curl_projection (p.u r)
  rw [m.scalarProjection_apply] at he
  change ⟪curl Ω (A.jet (p.u r)),_⟫_ℝ = ⟪A.gradCurl (p.u r),_⟫_ℝ
  rw [← he,gradCurl,sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro i hmem
  have heq : ⟪m.G i,∫ y in (0:ℝ)..b, P y⟫_ℝ =
      ∫ y in (0:ℝ)..b, ⟪m.G i,P y⟫_ℝ :=
    ((innerSL ℝ (m.G i)).intervalIntegral_comp_comm hi).symm
  rw [real_inner_smul_left,real_inner_smul_left,inner_sub_right,hq i hmem b hb,
    hq i hmem 0 ⟨le_rfl,hb.1.trans hb.2⟩,intervalIntegral.integral_same,add_zero,
    add_sub_cancel_left,heq]

end ModeSystem

end LocalizedBoundary
