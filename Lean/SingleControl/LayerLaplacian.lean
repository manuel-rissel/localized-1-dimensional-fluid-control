module
public import SingleControl.LayerDerivative
import Mathlib.Tactic.Ring

/-! # Laplacian of the local stream corrector -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {a d : Plane → ℝ} {H J β : ℝ → ℝ}

def cross (a d : Plane → ℝ) (x : Plane) :=
  2 * (fderiv ℝ a x (1,0) * fderiv ℝ d x (1,0) +
    fderiv ℝ a x (0,1) * fderiv ℝ d x (0,1)) + a x * planarLap d x

theorem cross_continuous (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d) :
    Continuous (cross a d) := by
  have h := ha.continuous_fderiv (by simp)
  have g := hd.continuous_fderiv (by simp)
  exact (continuous_const.mul (((h.clm_apply continuous_const).mul
    (g.clm_apply continuous_const)).add ((h.clm_apply continuous_const).mul
    (g.clm_apply continuous_const)))).add (ha.continuous.mul (lap_continuous hd))

theorem corrector_lap (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hH : ∀ r, HasDerivAt H (J r) r) (hJ : ∀ r, HasDerivAt J (β r) r)
    (p : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : Plane) :
    planarLap (corrector a d H p σ) x =
      a x * ‖gradient d x‖^2 * β (phase d p σ x) -
        σ * J (phase d p σ x) * cross a d x +
        σ^2 * H (phase d p σ x) * planarLap a x := by
  rw [planarLap,corrector_second ha hd hH hJ p hσ,
    corrector_second ha hd hH hJ p hσ,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,gradient_zero,gradient_one,cross,planarLap]
  ring

def matching (a d g : Plane → ℝ) (H : ℝ → ℝ) (p σ : ℝ) :=
  corrector a d H p σ - (σ^2 * H p) • g

variable {Ω : Set Plane} {g : Plane → ℝ}

theorem matching_wall (hd : ∀ y ∈ frontier Ω, d y = 0)
    (hg : EqOn g a (frontier Ω)) (H : ℝ → ℝ) (p σ : ℝ) :
    ∀ y ∈ frontier Ω, matching a d g H p σ y = 0 := by
  intro y hy
  simp [matching,corrector,phase,hd y hy,hg hy,sq]

theorem matching_lap (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hH : ContDiff ℝ ∞ H) (hg : ContDiff ℝ ∞ g)
    (hl : ∀ x ∈ Ω, planarLap g x = 0) (p σ : ℝ) {x : Plane} (hx : x ∈ Ω) :
    planarLap (matching a d g H p σ) x = planarLap (corrector a d H p σ) x := by
  have hsc : ContDiff ℝ ∞ ((σ^2 * H p) • g) := hg.const_smul (σ^2 * H p)
  rw [matching,lap_difference (corrector_smooth ha hd hH p σ) hsc,lap_scale _ hg,
    hl _ hx,mul_zero,sub_zero]

end SingleControl.Reversal
