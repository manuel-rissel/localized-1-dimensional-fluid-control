module
public import SingleControl.LastCutEffective
public import SingleControl.ResetEvolutionTiming
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translation of the body force when a free endpoint is read earlier -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open SingleControl.Reset
variable {f g : Drive Ω b} {P : Set (Data Ω b)}

abbrev GlobalForce (Ω : Set Plane) := Lp (H Ω) 2 (volume : Measure ℝ)

def extend (f : Drive Ω b) : GlobalForce Ω :=
  ((memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp f)).toLp _

theorem extend_ae (f : Drive Ω b) :
    ⇑(extend f) =ᵐ[volume] (Icc (0:ℝ) b).indicator (⇑f) :=
  ((memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp f)).coeFn_toLp

theorem extend_isometry : Isometry (extend (Ω := Ω) (b := b)) := by
  apply Isometry.of_dist_eq
  intro f g
  have he : ⇑(extend f - extend g : GlobalForce Ω) =ᵐ[volume]
      (Icc (0:ℝ) b).indicator (⇑(f-g)) := by
    filter_upwards [extend_ae f,extend_ae g,Lp.coeFn_sub (extend f) (extend g),
      (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub f g)] with t hf hg h₁ h₂
    rw [h₁,Pi.sub_apply,hf,hg]
    by_cases ht : t ∈ Icc 0 b
    · rw [indicator_of_mem ht,indicator_of_mem ht,indicator_of_mem ht,h₂ ht,Pi.sub_apply]
    simp [ht]
  rw [dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae he,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc]

def slide (f : Drive Ω b) (δ t : ℝ) := (Icc (0:ℝ) b).indicator (⇑f) (t-δ)

def shiftAll (f : Drive Ω b) (δ : ℝ) : GlobalForce Ω :=
  Lp.compMeasurePreserving (fun t => t-δ) (measurePreserving_sub_right volume δ) (extend f)

theorem shift_continuous :
    Continuous (fun z : Drive Ω b × ℝ => shiftAll z.1 z.2) := by
  let g : Drive Ω b × ℝ → C(ℝ,ℝ) := fun z => ⟨fun t => t-z.2,continuous_id.sub continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst.snd)
  exact (extend_isometry.continuous.comp continuous_fst).compMeasurePreservingLp hg
    (fun z => measurePreserving_sub_right volume z.2) (by norm_num)

theorem shift_ae (f : Drive Ω b) (δ : ℝ) :
    ⇑(shiftAll f δ) =ᵐ[volume] slide f δ :=
  let h := measurePreserving_sub_right volume δ
  (Lp.coeFn_compMeasurePreserving (extend f) h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (extend_ae f))

theorem shift_zero (f : Drive Ω b) : shiftAll f 0 = extend f := by
  apply Lp.ext
  filter_upwards [shift_ae f 0,extend_ae f] with t h h'
  rw [h,h',slide,sub_zero]

theorem slide_mem (f : Drive Ω b) (δ : ℝ) :
    MemLp (slide f δ) 2 (volume.restrict (Icc (0:ℝ) b)) :=
  ((Lp.memLp (shiftAll f δ)).ae_eq (shift_ae f δ)).mono_measure Measure.restrict_le_self

theorem slide_cost (f g : Drive Ω b) (δ : ℝ) :
    cost (slide f δ-⇑g) 0 b ≤ ‖shiftAll f δ-extend g‖^2 := by
  have he : cost (slide f δ-⇑g) 0 b =
      ∫ t in Ioo 0 b, ‖(shiftAll f δ - extend g : GlobalForce Ω) t‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (shift_ae f δ),ae_restrict_of_ae (extend_ae g),
      ae_restrict_of_ae (Lp.coeFn_sub (shiftAll f δ) (extend g)),ae_restrict_mem measurableSet_Ioo]
      with t hf hg ha ht
    rw [ha,Pi.sub_apply,Pi.sub_apply,hf,hg,indicator_of_mem (Ioo_subset_Icc_self ht)]
  rw [he,Lp.norm_sq_eq_integral_norm_sq]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((Lp.memLp _).integrable_norm_pow (by norm_num))

end SingleControl.Cut
