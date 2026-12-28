module
public import SingleControl.InjectLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Two estimates for a depth cutoff -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


def window : ℝ → ℝ := Ages.window 0 0

theorem window_smooth : ContDiff ℝ ∞ window := (Ages.window 0 0).contDiff

theorem window_zero : window 0 = 1 := (Ages.window 0 0).one_of_mem_closedBall
  (by simp [Ages.window,Ages.width])

theorem window_off (t : ℝ) (ht : 1 < |t|) : window t = 0 :=
  (Ages.window 0 0).zero_of_le_dist
    (by simpa [Ages.window,Ages.width,Real.dist_eq] using ht.le)

theorem window_bound (t : ℝ) : |window t| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ window t from (Ages.window 0 0).nonneg)]
  exact (Ages.window 0 0).le_one

def nearWall (f : Plane → ℝ) (r : ℝ) := sectionValue window r f
def farWall (f : Plane → ℝ) (r : ℝ) (x : Plane) := 1 - nearWall f r x

theorem near_smooth (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (nearWall f r) :=
  section_smooth window_smooth hf r

theorem far_smooth (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (farWall f r) :=
  contDiff_const.sub (near_smooth hf r)

theorem far_grad (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : Plane) :
    gradient (farWall f r) x = -(deriv window (f x/r)/r) • gradient f x := by
  have he : gradient (farWall f r) x = -gradient (nearWall f r) x := by
    change gradMap (fderiv ℝ (fun y => 1 - nearWall f r y) x) =
      -gradMap (fderiv ℝ (nearWall f r) x)
    rw [fderiv_const_sub,map_neg]
  rw [he,nearWall,section_grad window_smooth hf,neg_smul]

theorem window_estimates (dom : Domain Ω Γ) (hf : Depth Ω f) :
    ∃ C > 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ x : Scalar Ω, ⇑x =ᵐ[volume.restrict Ω] nearWall f r → ‖x‖^2 ≤ C*r) ∧
      ∀ D : H Ω, ⇑D =ᵐ[volume.restrict Ω] gradient (farWall f r) → ‖D‖^2 ≤ C/r := by
  obtain ⟨K,hK,hk⟩ := cutoff_bound (smooth_deriv window_smooth) (off_deriv window_off)
  obtain ⟨N,hN⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (continuous_gradient hf.smooth).continuousOn
  obtain ⟨B,hB,hb⟩ := hf.volume_bound dom
  let C := 1+B+B*(K*|N|)^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with r hh hr
  have hr' : 0 < r := hr
  have h₀ (x : Plane) (hx : r < |f x|) : 1 < |f x/r| := by
    rw [abs_div,abs_of_pos hr']
    exact (one_lt_div hr').mpr hx
  constructor
  · intro x hx
    have hy := layer_norm x hx hf dom (fun y _ hy => window_off _ (h₀ y hy)) (M := 1)
      (fun y _ => by rw [Real.norm_eq_abs]; exact window_bound _)
    rw [one_pow,mul_one] at hy
    have hc : B ≤ C := by
      unfold C
      exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
    exact (hy.trans hh).trans (mul_le_mul_of_nonneg_right hc hr'.le)
  · intro D hD
    have h₁ (x : Plane) (_ : x ∈ Ω) (hx : r < |f x|) : gradient (farWall f r) x = 0 := by
      rw [far_grad hf.smooth,off_deriv window_off _ (h₀ x hx),zero_div,neg_zero,zero_smul]
    have h₂ (x : Plane) (hx : x ∈ strip Ω f r) :
        ‖gradient (farWall f r) x‖ ≤ K/r*|N| := by
      rw [far_grad hf.smooth,norm_smul,norm_neg,Real.norm_eq_abs,abs_div,abs_of_pos hr']
      exact mul_le_mul (div_le_div_of_nonneg_right (hk _) hr'.le)
        ((hN _ (subset_closure hx.1)).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
    refine (layer_norm D hD hf dom h₁ h₂).trans
      ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_)
    rw [show B*r*(K/r*|N|)^2 = (B*(K*|N|)^2)/r by field_simp]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 1+B)) hr'.le

end SingleControl.Injection
