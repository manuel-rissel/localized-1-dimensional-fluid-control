module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedRegularity
public import ControlFoundations.EnergyUniquenessLimit

/-!
# Free propagation across a positive gap

The phase-space endpoint after any fixed positive time is continuous
for the energy norm on the initial velocity. The proof first upgrades
convergence of smooth reference trajectories on delayed intervals. To
pass to moving initial data, use the same approximating forces for the
whole sequence and choose one smooth reference from each row.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TerminalSmoothing

open Set Filter MeasureTheory FlowAnalysis Registry RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation ForcedEvolution PhysicalPhaseSpace
open PhysicalObservations (physical realization realization_realize)
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

variable {ν T : ℝ} {f u : ℝ → L2} {x : L2} {m r : ℕ}

/-- The physical state uniquely determines its phase representative. -/
theorem realization_injective (m : ℕ) : Function.Injective (realization m) := by
  intro x y h
  have he : PeriodRealSobolev.rescale period_pos (m : ℝ) x =
      PeriodRealSobolev.rescale period_pos (m : ℝ) y := Subtype.ext h
  simpa only [PeriodRealSobolev.normalize_rescale] using
    congrArg (PeriodRealSobolev.normalize period_pos (m : ℝ)) he

/-- At the positive endpoint the energy approximation converges in the
strong phase norm, even when the incoming velocities converge only in L². -/
theorem endpoint_limit (hν : 0 < ν) (hT : 0 < T)
    (hf : PrescribedForce r T f) (hu : Solution ν T x f u)
    (y : phase (max 2 r)) (hy : realization (max 2 r) y.val = u T)
    (F : ℕ → Family)
    (hF : Tendsto (fun n => ∫ t in Icc 0 T,
      ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0))
    (hC : ForceCauchy (max 2 r) T F)
    (hB : ∃ B : ℝ, ∀ n, (∫ t in Icc 0 T,
      ‖realize (max 2 r - 1) (field (F n) t)‖ ^ 2) ≤ B)
    (v : ℕ → Reference (ν / period^2) T)
    (hv : ∀ n, (v n).force = F n)
    (hx : Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x)) :
    Tendsto (fun n => realize (max 2 r) ((v n).state T)) atTop (𝓝 y.val) := by
  let m := max 2 r
  have hi := memLp_data hf.1
  have hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖drive (v n) s - f s‖ ^ 2)
      atTop (𝓝 0) := by simpa only [drive,hv] using hF
  have he := EnergyComparison.approximation hν hT hi hu v hx hh
  let d : DelayedBounds.Data m ν T x f u :=
    ⟨v,hx,hh,he,by simpa only [hv,ForceCauchy] using hC,by simpa only [hv] using hB⟩
  let _ : CompleteSpace (TorusSobolev.Sobolev (m : ℝ)) :=
    TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg m)
  have hc := d.uniform hν hi (le_max_left 2 r) (show T ∈ Ioc (0:ℝ) T from ⟨hT,le_rfl⟩)
  let z := limUnder atTop (fun n => realize m ((v n).state T))
  have hz : Tendsto (fun n => realize m ((v n).state T)) atTop (𝓝 z) :=
    (hc.cauchySeq (right_mem_Icc.mpr le_rfl)).tendsto_limUnder
  have hres : realization m z = u T := tendsto_nhds_unique_of_eventuallyEq
    (((realization m).continuous.tendsto _).comp hz)
    (he.tendsto_at (right_mem_Icc.mpr hT.le))
    (Eventually.of_forall fun n => realization_realize m ((v n).state T))
  have eq : z = y.val := realization_injective m (hres.trans hy.symm)
  exact eq ▸ hz

/-- Continuity at a fixed positive time from the energy topology to the
order-max(2,r) phase topology. The time interval is fixed before the
incoming tolerance is chosen. -/
theorem continuous_endpoint (hν : 0 < ν) (hT : 0 < T)
    (hf : PrescribedForce r T f) :
    ∃ S : C({x : L2 // Velocity x}, phase (max 2 r)),
      ∀ x, ∃ u, Solution ν T x.val f u ∧ realization (max 2 r) (S x).val = u T := by
  let X := {x : L2 // Velocity x}
  let m := max 2 r
  have hsol (x : X) : ∃ y : phase m, ∃ u, Solution ν T x.val f u ∧
      realization m y.val = u T := by
    obtain ⟨u,hu,⟨d⟩⟩ := DelayedBounds.construct hν hT hf x.property
    obtain ⟨w,_,hw⟩ := d.continuous_phase hν (memLp_data hf.1) (le_max_left 2 r)
      (show T ∈ Ioc (0:ℝ) T from ⟨hT,le_rfl⟩)
    exact ⟨w T,u,hu,hw T ⟨le_rfl,le_rfl⟩⟩
  choose S u hu hy using hsol
  refine ⟨⟨S,?_⟩,fun x => ⟨u x,hu x,hy x⟩⟩
  apply continuous_iff_seqContinuous.mpr
  intro x X₀ hx
  obtain ⟨F,hF,hC,B,hB⟩ := ForceDensity.cauchy_sequence hf
  have hrow (n : ℕ) : ∃ v : ℕ → Reference (ν / period^2) T,
      (∀ k, (v k).force = F k) ∧
      Tendsto (fun k => velocity (v k) 0) atTop (𝓝 (x n).val) ∧
      Tendsto (fun k => realize m ((v k).state T)) atTop (𝓝 (S (x n)).val) := by
    obtain ⟨w,hw,hw'⟩ := initial_sequence (x n).property
    obtain ⟨v,hv,hvF,_⟩ := ForcedExistence.of_sequences hν hT
      (memLp_data hf.1) w hw hw' F hF
    have hv' : Tendsto (fun k => velocity (v k) 0) atTop (𝓝 (x n).val) := by
      simpa only [velocity,hv] using hw'
    exact ⟨v,hvF,hv',endpoint_limit hν hT hf (hu _) _ (hy _) F hF hC ⟨B,hB⟩ v hvF hv'⟩
  choose v hv hix hty using hrow
  obtain ⟨a,_,ha,ha'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hdiag (n : ℕ) : ∃ k : ℕ, n ≤ k ∧
      dist (x n).val (velocity (v n k) 0) < a n ∧
      dist (realize m ((v n k).state T)) (S (x n)).val < a n := by
    obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_ge_atTop n).and
      (((Metric.tendsto_nhds.mp (hix n)) _ (ha n)).and
       ((Metric.tendsto_nhds.mp (hty n)) _ (ha n)))).exists
    exact ⟨k,hk,by rwa [dist_comm],h₂⟩
  choose k hk hin hout using hdiag
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let V := fun n => v n (k n)
  have hx' : Tendsto (fun n => (x n).val) atTop (𝓝 X₀.val) :=
    (continuous_subtype_val.tendsto X₀).comp hx
  have hV : Tendsto (fun n => velocity (V n) 0) atTop (𝓝 X₀.val) :=
    hx'.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hin n).le) ha')
  have hC' : ForceCauchy m T (fun n => F (k n)) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hC ε hε
    exact ⟨N,fun n hn l hl => hN _ (hn.trans (hk n)) _ (hl.trans (hk l))⟩
  have hlim := endpoint_limit hν hT hf (hu X₀) (S X₀) (hy X₀)
    (fun n => F (k n)) (hF.comp hk') hC' ⟨B,fun n => hB (k n)⟩
    V (fun n => hv n (k n)) hV
  exact tendsto_subtype_rng.mpr
    (hlim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hout n).le) ha'))

end ControlFoundations.TerminalSmoothing
