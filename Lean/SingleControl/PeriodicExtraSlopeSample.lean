module
public import SingleControl.PeriodicExtraSlopePath

/-! # Strong convergence of the approximating time derivatives -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev TorusSobolev
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes convection)
open PhysicalTranslatedControl (transportField)
open PhysicalSobolevLowering (lowerNat_norm_le lowerNat_realize)
open ControlFoundations.ForcedHighCauchy (interaction_bound convectionBound convectionBound_nonneg)
open ControlFoundations.SobolevObservations (H forget)
open ControlFoundations.PhysicalObservations (physical realization realization_realize)
open ControlFoundations.EnergyApproximation (velocity drive)
open SingleControl.PeriodicQuantitative
open SingleControl.TorusEvolution (Path)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j k : ℕ} {ν T b M : ℝ}

open Planar.Extras.TorusData
local notation "driveField" => PhysicalForcedReference.field
local notation "liftField" => SobolevObservations.field
local notation "τ" => volume.restrict (Icc b T)
variable {x : L2} {f u : ℝ → L2} {w : ℕ → Model ν T}

private theorem square_tail (hb : 0 ≤ b) (hf : MemL2Hs j T f) :
    Square j τ f := by
  have he : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  exact ⟨hf.1.mono_measure (Measure.restrict_mono_set _ he),
    ae_restrict_of_ae_restrict_of_subset he hf.2.1,
    hf.2.2.mono_measure (Measure.restrict_mono_set _ he)⟩

theorem slope_load (hb : 0 ≤ b) (h : Sample (j+1) k b x f u w) :
    ∃ (F : Path (H j) b T) (G : ℕ → Path (H j) b T),
      (fun t => forget j (F t)) =ᵐ[τ] f ∧
      (∀ n, (G n : ℝ → H j) =ᵐ[τ] fun t => liftField j (driveField (w n).force t)) ∧
      Tendsto G atTop (𝓝 F) := by
  have hg : Tendsto (fun n => cost j b T (drive (w n)) f) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      _ (show Tendsto (fun n => cost j 0 T (drive (w n)) f) atTop (𝓝 0) from h.flim)
    filter_upwards with n
    have ha : Square j (volume.restrict (Icc 0 T)) (drive (w n)) := drive_mem j _
    have hd : Square j (volume.restrict (Icc 0 T)) f := h.force
    exact integral_mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hb))
      (.of_forall fun _ => sq_nonneg _) (ha.sub hd).2.2
  obtain ⟨F,G,hF,hG,ht⟩ := path_lim (square_tail hb (j := j) h.force)
    (fun n => square_tail hb (drive_mem j (w n))) hg
  refine ⟨F,G,hF,fun n => ?_,ht⟩
  filter_upwards [hG n] with t hh
  exact Subtype.ext (hh.trans (realization_realize j _).symm)

theorem slope_state (hb : 0 ≤ b) (h : Sample (j+1) k b x f u w) :
    ∃ (U : Path (H (j+2)) b T) (V : ℕ → Path (H (j+2)) b T),
      (fun t => forget (j+2) (U t)) =ᵐ[τ] u ∧
      (∀ n, (V n : ℝ → H (j+2)) =ᵐ[τ] fun t => liftField (j+2) ((w n).state t)) ∧
      Tendsto V atTop (𝓝 U) := by
  obtain ⟨U,V,hU,hV,ht⟩ := path_lim h.strong.square
    (fun n => (reference_strong (j+1) hb (w n)).square) h.glim
  refine ⟨U,V,hU,fun n => ?_,ht⟩
  filter_upwards [hV n] with t hh
  exact Subtype.ext (hh.trans (realization_realize (j+2) _).symm)

theorem slope_uniform (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hk : 0 < b ∨ k = j) (hu : Solution ν T x f u) (h : Sample j k b x f u w) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc b T, ‖realize j ((w n).state t)‖ ≤ M := by
  obtain ⟨_,hs,_⟩ := reference_limit (m := j) le_rfl hν hT hb hk
    h.start h.force hu w h.xlim h.flim
  obtain ⟨U,hU,hU'⟩ := h.strong.1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  refine ⟨1 + period*B,?_⟩
  filter_upwards [hs 1 zero_lt_one] with n hn
  intro t ht
  have hz : MemHs j 0 := SobolevNorm.memHs j 0
  have he := hs_triangle' (mem_physical j ((w n).state t)) (h.strong.mem ht) hz
  rw [sub_zero,sub_zero,SobolevLimit.hsNorm_physical] at he
  have hq : hsNorm j (u t) ≤ period*B := by
    rw [← hU' t ht,ForceBochner.norm_eq]
    exact mul_le_mul_of_nonneg_left (hB t ht) period_pos.le
  exact ((le_mul_of_one_le_left (norm_nonneg _) period_ge).trans he).trans
    (add_le_add (hn t ht).le hq)

theorem slope_limit (hj : 2 ≤ j+1) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hk : 0 < b ∨ k = j+1) (hu : Solution ν T x f u) (h : Sample (j+1) k b x f u w) :
    ∃ (D : Path (H j) b T) (E : ℕ → Path (H j) b T),
      (∀ n, (E n : ℝ → H j) =ᵐ[τ] slopeField j (w n)) ∧ Tendsto E atTop (𝓝 D) := by
  obtain ⟨_,F,_,hF,hf⟩ := slope_load hb.1 h
  obtain ⟨_,U,_,hU,hu'⟩ := slope_state hb.1 h
  obtain ⟨E,hE⟩ := slope_paths hj hν.le hb.1 w
  obtain ⟨M,hM⟩ := slope_uniform hν hT hb hk hu h
  have hc : CauchySeq E := by
    apply slope_cauchy (c := slopeCost j ν M) hf.cauchySeq hu'.cauchySeq
    obtain ⟨N,hN⟩ := eventually_atTop.mp hM
    filter_upwards [eventually_ge_atTop (N,N)] with p hp
    filter_upwards [hE p.1,hE p.2,hF p.1,hF p.2,hU p.1,hU p.2,
      ae_restrict_mem measurableSet_Icc] with t h₁ h₂ hf₁ hf₂ hu₁ hu₂ ht
    rw [h₁,h₂,hf₁,hf₂,hu₁,hu₂]
    exact slope_dist hj hν.le _ _ _ _ (hN p.1 hp.1 t ht) (hN p.2 hp.2 t ht)
  let _ : CompleteSpace (H j) := PeriodRealSobolev.completeSpace_of_nonneg _ (Nat.cast_nonneg _)
  obtain ⟨D,hD⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨D,E,hE,hD⟩

end SingleControl.PeriodicExtra
