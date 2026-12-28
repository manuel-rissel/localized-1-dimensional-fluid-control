module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceSmall
public import ControlFoundations.ForcedPhase

/-!
# Restricting a single smooth approximation sequence to shifted intervals

The prescribed force is an almost-everywhere object. Translation is
measure preserving for the two restricted measures, so any exceptional
set remains negligible on the translated interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceCost

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalForcedReference ForcedEvolution
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {T a d : ℝ} {r m : ℕ} {f : ℝ → L2} {F : ℕ → Family}

theorem translate (a d : ℝ) :
    MeasurePreserving (fun t => a+t) (volume.restrict (Icc 0 d))
      (volume.restrict (Icc a (a+d))) := by
  have h := (measurePreserving_add_left volume a).restrict_preimage
    (measurableSet_Icc (a := a) (b := a+d))
  rwa [preimage_const_add_Icc,sub_self,add_sub_cancel_left] at h

theorem shift_mem (hf : MemL2Hs r T f) (ha : 0 ≤ a) (hb : a+d ≤ T) :
    MemL2Hs r d (fun t => f (a+t)) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc a (a+d) ⊆ Icc 0 T from Icc_subset_Icc ha hb)
  exact ForceBochner.memL2Hs_iff.mpr ⟨_,(hv.mono_measure hμ).comp_measurePreserving
    (translate a d),(translate a d).quasiMeasurePreserving.ae (he.filter_mono (ae_mono hμ))⟩

theorem shift_prescribed (hf : PrescribedForce r T f)
    (ha : 0 ≤ a) (_hd : 0 ≤ d) (hb : a+d ≤ T) :
    PrescribedForce r d (fun t => f (a+t)) := by
  refine ⟨shift_mem hf.1 ha hb,?_⟩
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc a (a+d) ⊆ Icc 0 T from Icc_subset_Icc ha hb)
  exact (translate a d).quasiMeasurePreserving.ae (hf.2.filter_mono (ae_mono hμ))

def shift (a : ℝ) (F : Family) : Family where
  value t := F.value (a+t)
  smooth := F.smooth.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  periodic t := F.periodic (a+t)

theorem field_shift (a : ℝ) (F : Family) (t : ℝ) :
    field (shift a F) t = field F (a+t) := rfl

theorem shift_integral (g : ℝ → ℝ) (a : ℝ) (hd : 0 ≤ d) :
    (∫ t in Icc 0 d, g (a+t)) = ∫ t in Icc a (a+d), g t := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := d) g a
  rwa [add_zero,intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hd),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at h

theorem shift_le {g : ℝ → ℝ} (hi : IntegrableOn g (Icc 0 T)) (hp : ∀ t, 0 ≤ g t)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    (∫ t in Icc 0 d, g (a+t)) ≤ ∫ t in Icc 0 T, g t := by
  rw [shift_integral g a hd]
  exact setIntegral_mono_set hi (Eventually.of_forall hp)
    (Eventually.of_forall (Icc_subset_Icc ha hb))

theorem shift_tendsto {g : ℕ → ℝ → ℝ}
    (hi : ∀ n, IntegrableOn (g n) (Icc 0 T)) (hp : ∀ n t, 0 ≤ g n t)
    (hl : Tendsto (fun n => ∫ t in Icc 0 T, g n t) atTop (𝓝 0))
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    Tendsto (fun n => ∫ t in Icc 0 d, g n (a+t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => integral_nonneg fun _ => hp n _) (fun n => shift_le (hi n) (hp n) ha hd hb)

theorem shift_cauchy (hc : ForceCauchy m T F) (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    ForceCauchy m d (fun n => shift a (F n)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N,fun n hn k hk => ?_⟩
  have hi := (((field_contDiff (F n) (m-1)).continuous.sub
    (field_contDiff (F k) (m-1)).continuous).norm.pow 2).integrableOn_Icc
    (μ := volume) (a := 0) (b := T)
  exact lt_of_le_of_lt (shift_le hi (fun _ => sq_nonneg _) ha hd hb) (hN n hn k hk)

end ControlFoundations.ForceCost
