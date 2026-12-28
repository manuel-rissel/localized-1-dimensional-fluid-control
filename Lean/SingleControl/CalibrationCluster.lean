module
public import SingleControl.CalibrationFunctional
public import SingleControl.ConeFrameFunctional
public import PDE.Analysis.WeakCompactness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weak limits of the full-period corrections -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open PDE.Analysis.WeakCompactness
open Planar.ArcControl SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

theorem wall_vector {a : ℝ → ℝ} (hL : 0 < L) {C : ℝ}
    (hm : Measurable a) (hb : ∀ s ∈ Ico (0:ℝ) L, |a s| ≤ C) :
    ∃ e : Wall L, ⇑e =ᵐ[volume.restrict (Ico (0:ℝ) L)] a ∧ ‖e‖ ≤ C*√L := by
  have hh : MemLp a 2 (volume.restrict (Ico (0:ℝ) L)) :=
    MemLp.of_bound hm.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Ico).mono
      fun s hs => (Real.norm_eq_abs _).trans_le (hb s hs))
  have hC := (abs_nonneg _).trans (hb 0 (left_mem_Ico.mpr hL))
  refine ⟨hh.toLp _,hh.coeFn_toLp,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [Lp.norm_sq_eq_integral_norm_sq,mul_pow,sq_sqrt hL.le]
  have hi : (∫ s in Ico (0:ℝ) L, ‖hh.toLp a s‖^2) =
      ∫ s in Ico (0:ℝ) L, ‖a s‖^2 := integral_congr_ae (hh.coeFn_toLp.mono fun s hs =>
    congrArg (fun t => ‖t‖^2) hs)
  rw [hi]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
    (by simp : volume (Ico (0:ℝ) L) < ⊤) (C := C^2) ?_).trans_eq ?_
  · intro s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb s hs) _
  rw [volume_real_Ico,sub_zero,max_eq_left hL.le]

variable {ι : Type*} {l : Filter ι} {C : ℝ}

theorem load_cluster (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    [l.NeBot] (e : ι → Wall L) (hb : ∀ᶠ i in l, ‖e i‖ ≤ C) :
    ∃ (a : Wall L) (U : Ultrafilter ι), (U : Filter ι) ≤ l ∧ ‖a‖ ≤ C ∧
      ∀ v, Tendsto (fun i => wallLoad tube h (e i) v) U (𝓝 (wallLoad tube h a v)) := by
  have hC := (norm_nonneg _).trans hb.exists.choose_spec
  let G (i : ι) := if ‖e i‖ ≤ C then e i else 0
  have hg : Bornology.IsBounded (range G) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C,?_⟩
    rintro _ ⟨i,rfl⟩
    unfold G
    split_ifs with hi
    · exact hi
    rwa [norm_zero]
  obtain ⟨a,U,hU,ha⟩ := exists_ultrafilter_tendsto_weak_of_isBounded_range_filter l G hg
  refine ⟨a,U,hU,norm_le_of_tendsto_of_norm_le ha ?_,?_⟩
  · filter_upwards [hb.filter_mono hU] with i hi
    change ‖G i‖ ≤ _
    rwa [show G i = e i from ite_eq_left hi]
  intro v
  refine (tendsto_evaluation ha ((wallLoad tube h).flip v)).congr' ?_
  filter_upwards [hb.filter_mono hU] with i hi
  change wallLoad tube h (G i) v = _
  rw [show G i = e i from ite_eq_left hi]

end SingleControl.Calibration
