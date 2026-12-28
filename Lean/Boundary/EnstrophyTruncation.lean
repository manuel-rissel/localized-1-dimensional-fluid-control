module
public import Boundary.EnstrophyIdentity
public import Boundary.AdvectiveBound

/-!
# Bounds independent of the velocity truncation

Continuity in a finite-dimensional space first gives integrability of
the flux. In the energy identity the entire transport contribution
vanishes, leaving a bound independent of the retained modes.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem curlFlux_memLp (l : VelocityInterpolation Ω K) (ν : ℝ)
    {μ : Measure ℝ} {u : ℝ → X Ω} {G F : ℝ → H Ω} {B C : ℝ}
    (hu : MemLp u 2 μ) (hf : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hg : ∀ᵐ t ∂μ, DirichletGraph (curl Ω (u t)) (G t))
    (hb : ∀ᵐ t ∂μ, ‖curl Ω (u t)‖^2 ≤ B) (hc : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ C) :
    MemLp (fun t => curlFlux ν (u t) (G t) (F t)) 2 μ := by
  have hz := (curl Ω).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hi := advect_memLp l hu hz hG hg hb hc
  have hj : MemLp (fun t => turnField Ω (F t)) 2 μ := by
    apply hf.of_le ((turnField Ω).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    exact Eventually.of_forall fun _ => (turnField_norm _).le
  exact (hi.sub (hG.const_smul ν)).add hj

namespace ModeSystem
variable {h : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {s : Finset m.ι} (A : ModeSystem h m l ν s) (x : X Ω) (F : ℝ → H Ω)
  (p : (A.system.projected A.j (val Ω x) F).EnergySolution T)

theorem gradCurl_memLp : MemLp (fun t => A.gradCurl (p.u t)) 2 τ := by
  have hc := A.gradCurl_continuous.comp_continuousOn p.continuous
  exact (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Icc)).mpr
    (hc.norm.pow 2).integrableOn_Icc

set_option maxHeartbeats 1000000 in
theorem enstrophy (hν : 0 < ν) (hf : MemLp F 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖curl Ω (A.jet (p.u t))‖^2 + ν * (∫ r in (0:ℝ)..t, ‖A.gradCurl (p.u r)‖^2) ≤
      ‖curl Ω x‖^2 + ν⁻¹ * (∫ r in Icc 0 T, ‖F r‖^2) := by
  let u := fun r => A.jet (p.u r)
  let G := fun r => A.gradCurl (p.u r)
  have hc : ContinuousOn u (Icc 0 T) := A.jet.continuous.comp_continuousOn p.continuous
  have hp : MemLp p.u 2 τ :=
    (memLp_two_iff_integrable_sq_norm (p.continuous.aestronglyMeasurable measurableSet_Icc)).mpr
      (p.continuous.norm.pow 2).integrableOn_Icc
  have hu : MemLp u 2 τ := A.jet.comp_memLp' hp
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((curl Ω).continuous.comp_continuousOn hc)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((val Ω).continuous.comp_continuousOn hc)
  have hg : ∀ᵐ r ∂τ, DirichletGraph (curl Ω (u r)) (G r) :=
    Eventually.of_forall fun r => A.curl_graph _
  have hG := A.gradCurl_memLp x F p
  have ha := curlFlux_memLp l ν hu hf hG hg
    (ae_restrict_of_forall_mem measurableSet_Icc
      (fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hB r hr) 2))
    (ae_restrict_of_forall_mem measurableSet_Icc hC)
  have he := h.enstrophy_estimate (z := fun r => curl Ω (u r)) hν hf hG ha hg t ht
    (A.enstrophy_identity x F p ha hG t ht)
  exact he.trans (add_le_add_left
    (pow_le_pow_left₀ (norm_nonneg _) (A.initial_curl x F p (ht.1.trans ht.2)) 2) _)

end ModeSystem

end LocalizedBoundary
