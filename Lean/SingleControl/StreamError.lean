module
public import SingleControl.AwayVelocity
public import Planar.InteriorProof.WallLaplacian

/-! # Comparing an inverse curl with the gradient of a smooth stream -/
@[expose] public section
namespace SingleControl.Reversal
open Set MeasureTheory Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane}
local notation "μ" => volume.restrict Ω

theorem stream_error (dom : Domain Ω Γ)
    (hA : A ⊆ frontier Ω) (hne : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 < q → q < δ/8 → 0 ≤ B → 0 < ε →
      ∀ (z : Scalar Ω) (v : Plane → ℝ), ContDiff ℝ ∞ v → (∀ x ∈ frontier Ω, v x = 0) →
        (∀ᵐ x ∂μ, |z x - planarLap v x| ≤ B) →
        (∀ᵐ x ∂μ, q < infDist x A → |z x - planarLap v x| ≤ ε) →
        ∀ᵐ x ∂μ, δ ≤ infDist x A →
          dist (curlVelocity dom z x) (turn (gradient v x)) ≤ C * (B*q^2+ε) := by
  obtain ⟨C,hC,hc⟩ := away_velocity dom hA hne hδ
  refine ⟨C,hC,?_⟩
  intro q B ε hq hq' hB hε z v hv hw hb he
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hm : MemLp (planarLap v) 2 μ := by
    obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
      (lap_continuous hv).continuousOn
    exact MemLp.of_bound (lap_continuous hv).aestronglyMeasurable M
      ((ae_restrict_mem dom.isOpen.measurableSet).mono fun _ h => hM _ (subset_closure h))
  let w : Scalar Ω := hm.toLp _
  have hw' : ⇑w =ᵐ[μ] planarLap v := hm.coeFn_toLp
  have hsub : ⇑(z-w) =ᵐ[μ] fun x => z x - planarLap v x := by
    filter_upwards [Lp.coeFn_sub z w,hw'] with x hx hx'
    exact hx.trans (congrArg (fun r => z x - r) hx')
  have ht := hc q B ε hq hq' hB hε (z-w)
    (by filter_upwards [hsub,hb] with x hx hy; rwa [hx])
    (by filter_upwards [hsub,he] with x hx hy; rwa [hx])
  rw [map_sub] at ht
  have hr : ⇑(curlVelocity dom w) =ᵐ[μ] turn ∘ gradient v :=
    Planar.Interior.laplace_reconstruction dom hv hw hw'
  filter_upwards [ht,Lp.coeFn_sub (curlVelocity dom z) (curlVelocity dom w),hr] with x h heq hr'
  simpa only [dist_eq_norm,heq,Pi.sub_apply,hr',Function.comp_apply] using h

end SingleControl.Reversal
