module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointMean
public import ControlFoundations.AdjointPush
public import ControlFoundations.AdjointScalar
public import ControlFoundations.AdjointStable
public import ControlFoundations.DistributionLocal

/-!
# Differentiation of a distribution against a moving test

The dual curve is differentiated weakly, with the test fixed. Its
operator norm is locally bounded. Only continuity on the test derivative
is needed to differentiate the pairing with a moving test.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionPairing

open Set Filter Asymptotics FlowAnalysis TorusFourier TorusSobolev
open RealSmoothSobolev PhysicalMean PhysicalMeanZeroDensity PhysicalPhaseSpace
open AdjointMean AdjointScalar AdjointStable AdjointTests
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem moving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {t a C : ℝ} {x : ℝ → E} {v : E} {L : ℝ → E →L[ℝ] ℝ}
    (hb : ∀ r ∈ s, ‖L r‖ ≤ C) (hx : HasDerivWithinAt x v s t)
    (hd : HasDerivWithinAt (fun r => L r (x t)) a s t)
    (hc : ContinuousWithinAt (fun r => L r v) s t) :
    HasDerivWithinAt (fun r => L r (x r)) (a + L t v) s t := by
  have h₁ : (fun r => L r (x r - x t - (r-t) • v)) =o[𝓝[s] t] fun r => r-t := by
    refine IsBigO.trans_isLittleO ?_ hx.isLittleO
    apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((L r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _))
  have h₂ : (fun r => L r v - L t v) =o[𝓝[s] t] fun _ => (1:ℝ) := by
    apply (isLittleO_one_iff ℝ).mpr
    simpa only [sub_self] using hc.tendsto.sub (tendsto_const_nhds (x := L t v))
  have h₃ := h₂.mul_isBigO (isBigO_refl (fun r : ℝ => r-t) (𝓝[s] t))
  simp only [one_mul] at h₃
  rw [hasDerivWithinAt_iff_isLittleO]
  refine ((hd.isLittleO.add h₁).add h₃).congr' ?_ (EventuallyEq.rfl)
  filter_upwards with r
  simp only [map_sub,map_smul,smul_eq_mul]
  ring

variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- The transposed equation only needs annihilation of the smooth
available velocities. This avoids dependence on a choice of extension
of a functional outside the real solenoidal subspace. -/
def Kills (A : Submodule ℝ (Sobolev (m:ℝ))) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ F : SmoothField, F ∈ solenoidalFields → realize m F ∈ A → L (realize m F) = 0

theorem local_curl (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (d : NormalizedLocalizedBump.Data ω) {L : Sobolev (m:ℝ) →L[ℝ] ℝ}
    (hL : Kills A L) : DistributionAffine.Local ω (psi m L) (ell d m L) := by
  intro F hs
  apply sub_eq_zero.mp
  rw [← pairing]
  apply hL _ (lerayField_divergence _)
  rw [realize_lerayField]
  exact hloc _ (support_center d _ hs) (mean_center d _)

/-- The space of tests in the chosen chart is nontrivial. -/
theorem inside (ho : IsOpen ω) (hne : ω.Nonempty) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ IsPreconnected O ∧ O.Nonempty ∧
      LocalTorusForcing.toTorus '' O ⊆ ω := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,rfl⟩ := LocalTorusForcing.toTorus_surjective p
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp
    (ho.preimage LocalTorusForcing.toTorus_continuous) x hp
  exact ⟨Metric.ball x r, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    ⟨x,Metric.mem_ball_self hr⟩,image_subset_iff.mpr hs⟩

end ControlFoundations.DistributionPairing
