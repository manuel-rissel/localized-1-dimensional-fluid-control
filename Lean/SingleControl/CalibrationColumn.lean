module
public import SingleControl.CalibrationWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Moment estimates in each normal column of the physical collar -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

/-- The normalized slot-end amplitude, extended by zero beyond the inner collar. -/
def actual (v : Field) (e ρ δ s : ℝ) : ℝ → ℝ :=
  (Icc (0:ℝ) (δ/ρ)).indicator (scaled v e ρ 1 s)

def columnConstant (B K : ℝ) :=
  max 0 (max (envelope B) (max (B*K) (comparisonConstant B K)))

theorem depth_valid (hℓ : 0 < ℓ) (hsmall : ℓ ≤ δ)
    (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ) : 1/θ ≤ δ/ρ := by
  have ht := hθ.1
  have hρ : 0 < ρ := by rw [hr]; positivity
  rw [div_le_div_iff₀ ht hρ,one_mul,hr,mul_comm δ]
  exact mul_le_mul (by simpa using pow_le_pow_of_le_one ht.le hθ.2 (show 1 ≤ 6 by norm_num))
    hsmall hℓ.le ht.le

theorem Decay.column (h : Decay p B K) (w : Windows L ℓ B q u a) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hsmall : ℓ ≤ δ) (h₁ : ρ ≤ 1) (hs : ℓ ≤ θ^2)
    (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hv : PassiveSlot g v b (wall a) L e ρ) (s : ℝ) :
    Column θ (columnConstant B K) (actual v e ρ δ s) (p.model a u 1 s) := by
  have ht := hθ.1
  have hℓ := w.width
  have hρ : 0 < ρ := by rw [hr]; positivity
  have hp := hv.packet hρ h₁ w.nn w.wall_bound hb
  have hm : 0 ≤ δ/ρ := by positivity
  have h₂ : δ/ρ ≤ 2*(δ/ρ) := by linarith
  have hc : 0 ≤ columnConstant B K := le_max_left _ _
  have h₀ : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨hθ,hc,?_,?_,?_,?_,?_⟩
  · have ha : ContinuousOn (scaled v e ρ 1 s) (Icc 0 (δ/ρ)) :=
      hp.valid.1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun z hz => ⟨h₀,mem_univ _,hz.1,hz.2.trans h₂⟩)
    classical
    convert ha.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc using 1
    funext y
    by_cases hy : y ∈ Icc 0 (δ/ρ) <;> simp [actual,hy]
  · exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((p.cells (u i)).H_cont 1)).measurable

  · intro z hz
    unfold actual
    by_cases hj : z ∈ Icc 0 (δ/ρ)
    · rw [indicator_of_mem hj]
      have he : envelope B ≤ columnConstant B K :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact ((hp.passive w.period).decay h₀ s hz.le (mul_le_mul_of_nonneg_left hj.2 (by norm_num))).trans
        (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    rw [indicator_of_notMem hj,abs_zero]
    exact mul_nonneg hc (exp_pos _).le
  · intro z hz
    have he : B*K ≤ columnConstant B K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact (h.model_bound w hK h₀ s hz.le).trans
      (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  · intro z hz
    have hj : z ∈ Icc 0 (δ/ρ) :=
      ⟨ht.le.trans hz.1,hz.2.trans (depth_valid hℓ hsmall hθ hr)⟩
    have he : comparisonConstant B K ≤ columnConstant B K :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [actual,indicator_of_mem hj]
    exact ((h.compare w hK hδ hρ h₁ hb hv h₀ s hj).trans
      (error_bound w.nn hK hδ hℓ hsmall hs hθ hr)).trans
      (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem Preparation.mass_model (p : Preparation b) (a : ι → ℝ → ℝ) (u : ι → ℝ)
    (s : ℝ) : (∫ z in Ioi (0:ℝ), p.model a u 1 s z) = ∑ i, a i s * p.M₀ (u i) := by
  unfold model
  rw [integral_finsetSum _ (fun i _ => (integrable _).const_mul (a i s))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

end SingleControl.Calibration
