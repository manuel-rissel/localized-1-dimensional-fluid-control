module
public import SingleControl.CalibrationWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The tangential scale and the residual on a full family of windows -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {p : Preparation b} {w : Windows L ℓ B q u a}

def Decay (p : Preparation b) (B K : ℝ) : Prop :=
  ∀ r : ℝ, |r| ≤ B → ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
    |(p.cells r).H t z| ≤ K * exp (-z) ∧ |(p.cells r).Hz t z| ≤ K * exp (-z)

theorem Preparation.decay (p : Preparation b) (hB : 0 ≤ B) :
    ∃ K ≥ 0, Decay p B K := by
  obtain ⟨K,hK,he⟩ := Cell.bounded_parameters p.smooth hB
  exact ⟨K,hK,fun r hr => he r hr (p.cells r)⟩

def cost (B K ℓ ρ : ℝ) :=
  (B*ℓ*B + ρ*(B+B^2))*B*K + ρ^2*B*(B/ℓ^2)*K + ρ*(B+B^2)*(B/ℓ)*K

theorem cost_nonneg (hB : 0 ≤ B) (hK : 0 ≤ K) (hℓ : 0 < ℓ) (hρ : 0 ≤ ρ) :
    0 ≤ cost B K ℓ ρ := by unfold cost; positivity

theorem Decay.model_bound (h : Decay p B K) (w : Windows L ℓ B q u a) (hK : 0 ≤ K)
    (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hz : 0 ≤ z) :
    |p.model a u t s z| ≤ B*K*exp (-z) := by
  have hB := w.nn
  unfold Preparation.model
  rw [mul_assoc]
  refine w.sum_bound (s := s) (by positivity) (fun i hi => by rw [(off hi).1,zero_mul]) ?_
  intro i _
  rw [abs_mul]
  exact mul_le_mul (w.amplitude i s) (h _ (w.level i) t ht z hz).1 (abs_nonneg _) hB

variable {α β γ : ℝ}

omit [Fintype ι] in
private theorem local_residual (h : Decay p B K) (w : Windows L ℓ B q u a)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hb : |b t| ≤ B)
    (hc : Coeff ρ (B+B^2) (q s * b t) z α β γ) (hd : α ≤ ρ^2*B)
    (i : ι) (hi : s ∈ tsupport (a i)) :
    |(u i*b t-γ)*(a i s * (p.cells (u i)).Hz t z) -
      α*(deriv (deriv (a i)) s * (p.cells (u i)).H t z) -
      β*(deriv (a i) s * (p.cells (u i)).H t z)| ≤ cost B K ℓ ρ := by
  have hℓ := w.width
  have hB := w.nn
  have hv : |u i*b t-γ| ≤ (B*ℓ*B+ρ*(B+B^2))*(1+z) := by
    rw [show u i*b t-γ = (u i-q s)*b t + (q s*b t-γ) by ring,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ hc.mismatch)
    rw [abs_mul]
    exact (mul_le_mul (w.close i s hi) hb (abs_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hz))
  have hh := h _ (w.level i) t ht z hz
  have he : (1+z)*exp (-z) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul,add_comm]
    exact add_one_le_exp z
  have ht' := hh.1.trans (mul_le_of_le_one_right hK
    (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))
  unfold cost
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul]
    refine (mul_le_mul hv (mul_le_mul (w.amplitude i s) hh.2 (abs_nonneg _) hB)
      (by positivity) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) he)
    ring
  · rw [abs_mul,abs_mul,abs_of_nonneg hc.nn,← mul_assoc]
    exact mul_le_mul (mul_le_mul hd (w.curvature i s) (abs_nonneg _) (by positivity)) ht'
      (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_mul,← mul_assoc]
    exact mul_le_mul (mul_le_mul hc.transport (w.slope i s) (abs_nonneg _) (by positivity))
      ht' (abs_nonneg _) (by positivity)

theorem Decay.residual (h : Decay p B K) (w : Windows L ℓ B q u a)
    (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 < z) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hb : |b t| ≤ B)
    (hc : Coeff ρ (B+B^2) (q s * b t) z α β γ) (hd : α ≤ ρ^2*B) :
    |(p.jet w D ht s hz).res α β γ| ≤ cost B K ℓ ρ := by
  have he : (p.jet w D ht s hz).res α β γ =
      ∑ i, ((u i*b t-γ)*(a i s * (p.cells (u i)).Hz t z) -
      α*(deriv (deriv (a i)) s * (p.cells (u i)).H t z) -
      β*(deriv (a i) s * (p.cells (u i)).H t z)) := by
    simp only [Jet.res,Preparation.jet,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine w.sum_bound (s := s) (cost_nonneg w.nn hK w.width hρ) ?_
    (local_residual h w (Ioo_subset_Icc_self ht) hz.le hρ hK hb hc hd)
  intro i hi
  obtain ⟨h₀,h₁,h₂⟩ := off hi
  simp [h₀,h₁,h₂]

end SingleControl.Calibration
