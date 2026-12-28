module
public import SingleControl.PeriodicExtraSlopeIntegral
public import Planar.Periodic.SmoothTargets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # A Sobolev-valued primitive of the actual limiting velocity -/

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
open Planar.Periodic (lowerSpace forget_lowerSpace)
open scoped Interval ENNReal
local notation "liftField" => SobolevObservations.field
local notation "τ" => volume.restrict (Icc b T)
variable {x : L2} {f u : ℝ → L2} {w : ℕ → Model ν T}
  {D : Path (H j) b T} {E : ℕ → Path (H j) b T}

theorem slope_point (h : Sample (j+1) k b x f u w) {t : ℝ} (ht : t ∈ Icc b T) :
    ∃ q : H j, forget j q = u t ∧
      Tendsto (fun n => liftField j ((w n).state t)) atTop (𝓝 q) := by
  have h₁ : j ≤ j+1 := Nat.le_succ _
  have h₂ (n : ℕ) : MemHs (j+1) (velocity (w n) t) := mem_physical _ _
  refine ⟨lowerSpace h₁ (pointLift (h.strong.mem ht)),forget_lowerSpace h₁ _,?_⟩
  have hl := pointLift_lim (h.strong.mem ht) h₂ (h.ulim t ht)
  apply (((lowerSpace h₁).continuous.tendsto _).comp hl).congr'
  filter_upwards with n
  exact Subtype.ext ((forget_lowerSpace h₁ (pointLift (h₂ n))).trans
    (realization_realize j _).symm)

theorem slope_primitive (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (hb : b ∈ Icc 0 T)
    (h : Sample (j+1) k b x f u w)
    (hE : ∀ n, (E n : ℝ → H j) =ᵐ[τ] slopeField j (w n))
    (hD : Tendsto E atTop (𝓝 D)) :
    ∃ q : H j, ∀ t ∈ Icc b T, forget j (q + ∫ s in b..t, D s) = u t := by
  let _ : CompleteSpace (H j) := PeriodRealSobolev.completeSpace_of_nonneg _ (Nat.cast_nonneg _)
  obtain ⟨q,_,hq⟩ := slope_point h (left_mem_Icc.mpr hb.2)
  refine ⟨q,fun t ht => ?_⟩
  obtain ⟨p,hp,hp'⟩ := slope_point h ht
  have he (n : ℕ) : liftField j ((w n).state b) + ∫ s in b..t, E n s =
      liftField j ((w n).state t) := by
    have hsub : uIcc b t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc hb.1 ht.2
    have hi : IntervalIntegrable (slopeField j (w n)) volume b t :=
      ((slope_continuous hj hν (w n)).mono hsub).intervalIntegrable
    have hh : (∫ s in b..t, E n s) = ∫ s in b..t, slopeField j (w n) s := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (hE n)
    rw [hh,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => slope_derivative j (w n) (hsub hs)) hi,add_sub_cancel]
  have hlim := (hq.add (slope_integrals hD ht)).congr' (.of_forall he)
  rw [tendsto_nhds_unique hlim hp',hp]

/-- This representative has its actual derivative in Hʲ and its
physical velocity agrees at every time, including both endpoints. -/
theorem slope_curve (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (hb : b ∈ Icc 0 T)
    (h : Sample (j+1) k b x f u w)
    (hE : ∀ n, (E n : ℝ → H j) =ᵐ[τ] slopeField j (w n))
    (hD : Tendsto E atTop (𝓝 D)) :
    ∃ A : ℝ → H j, (∀ t ∈ Icc b T, forget j (A t) = u t) ∧
      ∀ᵐ t ∂τ, HasDerivAt A (D t) t := by
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let _ : CompleteSpace (H j) := PeriodRealSobolev.completeSpace_of_nonneg _ (Nat.cast_nonneg _)
  obtain ⟨q,hq⟩ := slope_primitive hj hν hb h hE hD
  refine ⟨fun t => q + ∫ s in b..t, D s,hq,?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb.2).mpr
    ((Lp.memLp D).integrable (by norm_num))
  have hd := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hb.2] at hd
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hd] with t ht ha
  exact (ha ht b (left_mem_Icc.mpr hb.2)).const_add q

end SingleControl.PeriodicExtra
