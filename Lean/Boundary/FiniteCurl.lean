module
public import Boundary.CurlFlux
public import Boundary.GalerkinBalance

/-!
# Vorticity of a finite velocity trajectory

The omitted velocity coefficients vanish. The same holds after taking
curl, so the scalar-valued trajectory and its gradient have finite
expansions using the very same indices as the velocity.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace ModeSystem
variable {h : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {s : Finset m.ι} (A : ModeSystem h m l ν s)

theorem curl_projection (v : EuclideanSpace ℝ (↥s)) :
    m.scalarProjection s (curl Ω (A.jet v)) = curl Ω (A.jet v) := by
  rw [m.scalarProjection_apply]
  have hs := m.scalar_expansion (curl Ω (A.jet v))
  exact (hasSum_sum_of_ne_finset_zero (s := s)
    (f := fun i => ⟪m.e i,curl Ω (A.jet v)⟫_ℝ • m.e i)
    (fun i hi => by rw [h.curl_coeff,A.value,A.omitted i hi,mul_zero,zero_smul])).unique hs

def gradCurl (v : EuclideanSpace ℝ (↥s)) : H Ω :=
  ∑ i ∈ s, ⟪m.e i,curl Ω (A.jet v)⟫_ℝ • m.G i

theorem curl_graph (v : EuclideanSpace ℝ (↥s)) :
    DirichletGraph (curl Ω (A.jet v)) (A.gradCurl v) := by
  have hg := Galerkin.graph m s (fun i _ => ⟪m.e i,curl Ω (A.jet v)⟫_ℝ) 0
  have he := A.curl_projection v
  rw [m.scalarProjection_apply] at he
  unfold Galerkin.scalar at hg
  rw [he] at hg
  exact hg

theorem gradCurl_continuous : Continuous A.gradCurl := by
  unfold gradCurl
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.inner (𝕜 := ℝ) ((curl Ω).continuous.comp A.jet.continuous)).smul continuous_const

variable (x : X Ω) (F : ℝ → H Ω)
  (p : (A.system.projected A.j (val Ω x) F).EnergySolution T)

include p in
theorem projected_velocity (i : m.ι) (hi : i ∈ s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ⟪(m.velocity i).val,val Ω (A.jet (p.u t))⟫_ℝ = ⟪(m.velocity i).val,val Ω x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν F (fun r => A.jet (p.u r)) r (h.modeJet m i) := by
  obtain ⟨w,hw⟩ := A.contains i hi
  have hj : A.j w = (m.velocity i).val := by rw [← A.value,hw,h.modeJet_val]
  rw [A.value,← hj,A.system.projected_test A.j (val Ω x) F p w ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [A.diffusion,A.convection,hw,hj,velocityRHS_apply,h.modeJet_val]
  abel

include p in
theorem initial_curl (hT : 0 ≤ T) :
    ‖curl Ω (A.jet (p.u 0))‖ ≤ ‖curl Ω x‖ := by
  have he : curl Ω (A.jet (p.u 0)) = m.scalarProjection s (curl Ω x) := by
    rw [← A.curl_projection,m.scalarProjection_apply,m.scalarProjection_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h.curl_coeff,h.curl_coeff,A.projected_velocity x F p i hi 0 ⟨le_rfl,hT⟩,
      intervalIntegral.integral_same,add_zero]
  rw [he]
  exact m.scalarProjection_bound s (curl Ω x)

end ModeSystem

end LocalizedBoundary
