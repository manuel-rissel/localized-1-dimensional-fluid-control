module
public import SingleControl.CalibrationResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform comparison in the wall collar, including the diffusion scale -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {p : Preparation b} {g : Geometry q δ B} {v : Field}

def envelope (B : ℝ) := 2*(B+B^2)*exp (B+B^2+1)
def error (B K δ ℓ ρ : ℝ) :=
  (envelope B + B*K) * exp (-(δ/ρ)) + cost B K ℓ ρ

theorem Decay.compare (h : Decay p B K) (w : Windows L ℓ B q u a) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hv : PassiveSlot g v b (wall a) L e ρ)
    (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hz : z ∈ Icc 0 (δ/ρ)) :
    |scaled v e ρ t s z - p.model a u t s z| ≤ error B K δ ℓ ρ := by
  have hB := w.nn
  have hp := hv.packet hρ h₁ hB w.wall_bound hb
  let d := δ/ρ
  have hd : 0 < d := div_pos hδ hρ
  have h₂ : d ≤ 2*d := by linarith
  let M := (envelope B + B*K)*exp (-d)
  have hM : 0 ≤ M := by unfold M envelope; positivity
  have hc := cost_nonneg w.nn hK w.width hρ.le
  refine le_trans ?_ (add_le_add (le_refl M) (mul_le_of_le_one_right hc ht.2))
  apply Cylinder.compare w.period hc (hp.valid.restrict h₂) (p.valid w) _ _ _ _ ht s hz
  · intro x y hy
    rw [hp.init x y ⟨hy.1,hy.2.trans h₂⟩,p.initial x hy.1,sub_zero,abs_zero]
    exact hM
  · intro r hr x
    rw [hp.wall r hr x,p.edge hr x,sub_self,abs_zero]
    exact hM
  · intro r hr x
    have h₃ := (hp.passive w.period).decay hr x hd.le le_rfl
    have h₄ := h.model_bound w hK hr x hd.le
    unfold M
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add h₃ h₄)

  intro r hr x y hy
  have ht' : clock e ρ r ∈ Ioo (e-ρ^2) e := by
    unfold clock
    constructor <;> nlinarith [mul_pos (sq_pos_of_pos hρ) hr.1,
      mul_neg_of_pos_of_neg (sq_pos_of_pos hρ) (sub_neg.mpr hr.2)]
  have hy' : y ∈ Ioo 0 (2*(δ/ρ)) := ⟨hy.1,hy.2.trans_le h₂⟩
  have hd' : ρ*y ∈ Ioo 0 (2*δ) := by
    refine ⟨mul_pos hρ hy.1,?_⟩
    have h' := hy'.2
    rw [← mul_div_assoc] at h'
    rw [mul_comm]
    exact (lt_div_iff₀ hρ).mp h'
  obtain ⟨j,hj⟩ := hv.pde _ ht' x _ hd'
  rw [clock_phase e r hρ] at hj
  have hr' := hb r (Ioo_subset_Icc_self hr)
  have hg := g.coeff hρ h₁ hB hr' x hy'
  have hdiff : g.α ρ x y ≤ ρ^2*B := mul_le_mul_of_nonneg_left
    (g.bounds x _ (Ioo_subset_Icc_self hd')).2.1 (sq_nonneg _)
  refine ⟨(j.scaled hρ).restrict h₂,p.jet w d hr x hy.1,_,_,_,hg.nn,?_,
    h.residual w hr hy.1 hρ.le hK hr' hg hdiff⟩
  exact (Jet.scaled_res g b j hρ).trans (by rw [hj,mul_zero])

end SingleControl.Calibration
