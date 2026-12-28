module
public import SingleControl.CalibrationPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform bounds on the normalizing mass of the half-line packet -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

/-- The preparation profile has a nonzero integral. -/
structure Preparation (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  support : tsupport b ⊆ Ioo 0 1
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ b t
  positive : ∃ s ∈ Ioo (0:ℝ) 1, 0 < b s

def mass (c : Cell b r) := ∫ z in Ioi (0:ℝ), c.H 1 z

theorem integrable (c : Cell b r) : IntegrableOn (c.H 1) (Ioi (0:ℝ)) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul c.C).mono'
    (c.H_cont 1).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    using (c.decay 1 ⟨zero_le_one,le_rfl⟩ z hz.out.le).1

theorem mass_positive (c : Cell b r) (hb : Preparation b) : 0 < mass c := by
  obtain ⟨s,hs,he⟩ := hb.positive
  obtain ⟨d,hd,hd'⟩ := terminal_positive c hb.nonneg hs he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] c.H 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      using nonneg c hb.nonneg ⟨zero_le_one,le_rfl⟩ hz.out.le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hn (integrable c)).mpr ?_
  apply lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) d) by
    rw [Real.volume_Ioo,sub_zero]; exact ENNReal.ofReal_pos.mpr hd)
  exact measure_mono fun z hz => ⟨(hd' z hz).ne',hz.1⟩

theorem mass_continuous (f : ∀ r, Cell b r) (hb : Preparation b) :
    Continuous (fun r => mass (f r)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.smooth.continuous.continuousOn
  have hB₀ := (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  rw [continuous_iff_continuousAt]
  intro r
  apply tendsto_integral_filter_of_dominated_convergence
      (F := fun s => (f s).H 1) (f := (f r).H 1) (μ := volume.restrict (Ioi (0:ℝ)))
      (fun z => (B * exp ((|r|+1)*B+2)) * exp (-z))
  · exact Eventually.of_forall fun s => (integrable (f s)).aestronglyMeasurable
  · filter_upwards [(continuous_abs.continuousAt (x := r)).eventually
      (gt_mem_nhds (lt_add_one |r|))] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (f s).uniform_decay hB₀ hB hs.le ⟨zero_le_one,le_rfl⟩ hz.out.le
  · exact (integrableOn_exp_neg_Ioi 0).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (Cell.value_continuous f ⟨zero_le_one,le_rfl⟩ hz.out.le).continuousAt.tendsto

def Preparation.cells (hb : Preparation b) (r : ℝ) : Cell b r :=
  Classical.choice (Cell.exists hb.smooth hb.support r)

def Preparation.M₀ (hb : Preparation b) (r : ℝ) := mass (hb.cells r)

theorem Preparation.mass_bounds (hb : Preparation b) (hR : 0 ≤ R) :
    ∃ m > 0, ∃ M ≥ 0, ∀ r : ℝ, |r| ≤ R → m ≤ hb.M₀ r ∧ hb.M₀ r ≤ M := by
  have hs : (Icc (-R) R).Nonempty := ⟨0,neg_nonpos.mpr hR,hR⟩
  have hc : Continuous hb.M₀ := mass_continuous hb.cells hb
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn hs hc.continuousOn
  obtain ⟨b,_,hb'⟩ := isCompact_Icc.exists_isMaxOn hs hc.continuousOn
  exact ⟨hb.M₀ a,mass_positive _ hb,hb.M₀ b,(mass_positive _ hb).le,
    fun _ hr => ⟨ha (abs_le.mp hr),hb' (abs_le.mp hr)⟩⟩

end SingleControl.Calibration
