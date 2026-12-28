module
public import SingleControl.PeriodicExtraSlopePrimitive

/-! # Pointwise control of the derivative along the limiting solution -/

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

open Planar.Periodic (lowerSpace forget_lowerSpace)
open Planar.Extras.TorusData
local notation "driveField" => PhysicalForcedReference.field
local notation "liftField" => SobolevObservations.field
local notation "τ" => volume.restrict (Icc b T)
variable {x : L2} {f u : ℝ → L2} {w : ℕ → Model ν T}
  {D : Path (H j) b T} {E : ℕ → Path (H j) b T}

theorem slope_norm_limit {m : ℕ} (hm : m ≤ j) {F : ℕ → H j} {G : H j}
    (h : Tendsto F atTop (𝓝 G)) :
    Tendsto (fun n => hsNorm m (forget j (F n))) atTop (𝓝 (hsNorm m (forget j G))) := by
  have he (a : H j) : hsNorm m (forget j a) = period * ‖lowerSpace hm a‖ := by
    rw [← forget_lowerSpace hm a,SobolevObservations.hsNorm_eq]
  simp only [he]
  exact (((lowerSpace hm).continuous.tendsto _).comp h).norm.const_mul _

theorem slope_at (hj : 2 ≤ j+1) (hν : 0 ≤ ν) {t : ℝ}
    {F : H j} {U : H (j+2)} {V : H j}
    (hf : Tendsto (fun n => liftField j (driveField (w n).force t)) atTop (𝓝 F))
    (hu : Tendsto (fun n => liftField (j+2) ((w n).state t)) atTop (𝓝 U))
    (hd : Tendsto (fun n => slopeField j (w n) t) atTop (𝓝 V)) :
    hsNorm j (forget j V) ≤
      ν * hsNorm (j+2) (forget (j+2) U) + hsNorm j (forget j F) +
      (4 * constant (j+1)) * hsNorm 2 (forget (j+2) U) * hsNorm (j+1) (forget (j+2) U) := by
  have h₁ := ((slope_norm_limit le_rfl hu).const_mul ν).add (slope_norm_limit le_rfl hf)
  have h₂ := ((slope_norm_limit (show 2 ≤ j+2 by omega) hu).const_mul
    (4 * constant (j+1))).mul (slope_norm_limit (Nat.le_succ (j+1)) hu)
  refine le_of_tendsto_of_tendsto (slope_norm_limit le_rfl hd) (h₁.add h₂) ?_
  filter_upwards with n
  simp only [SobolevObservations.forget_field]
  exact slope_estimate hj hν (w n) t

/-- Take one subsequence for all three strong L² limits, then pass the
sharp bound at almost every time. -/
theorem slope_bound (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (hb : 0 ≤ b)
    (h : Sample (j+1) k b x f u w)
    (hE : ∀ n, (E n : ℝ → H j) =ᵐ[τ] slopeField j (w n))
    (hD : Tendsto E atTop (𝓝 D)) :
    ∀ᵐ t ∂τ, hsNorm j (forget j (D t)) ≤
      ν * hsNorm (j+2) (u t) + hsNorm j (f t) +
      (4 * constant (j+1)) * hsNorm 2 (u t) * hsNorm (j+1) (u t) := by
  obtain ⟨F,G,hf,hG,hF⟩ := slope_load hb h
  obtain ⟨U,V,hu,hV,hU⟩ := slope_state hb h
  obtain ⟨α,hα,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨β,hβ,hb'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hU.comp hα.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨γ,hγ,hc⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hD.comp hα.tendsto_atTop).comp hβ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hf,hu,ha,hb',hc,ae_all_iff.mpr hG,ae_all_iff.mpr hV,ae_all_iff.mpr hE]
    with t hft hut hat hbt hct hGt hVt hEt
  rw [← hft,← hut]
  let q := fun n => α (β (γ n))
  refine slope_at (w := fun n => w (q n)) (t := t) hj hν ?_ ?_ ?_
  · exact ((hat.comp hβ.tendsto_atTop).comp hγ.tendsto_atTop).congr'
      (.of_forall fun n => hGt (q n))
  · exact (hbt.comp hγ.tendsto_atTop).congr' (.of_forall fun n => hVt (q n))
  · exact hct.congr' (.of_forall fun n => hEt (q n))

end SingleControl.PeriodicExtra
