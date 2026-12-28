module
public import SingleControl.InjectFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence of the nonlinear correction -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

/-- A heat profile P is supplied before any external body force or
incoming vorticity. J drives the homogeneous correction. -/
theorem nonlinear_heat (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hS : 0 < S)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : Bounded dom S A P) (hp : Mixed S B P)
    (hx : ‖x‖ ≤ 1) (hf : MemLp F 2 τ) (hw : work S F ≤ 1/4)
    (hsmall : budget dom K S A B ≤ 1/4) :
    ∃ J, MemLp J 2 τ ∧ ∃ p : HeatPath 1 S x J, J =ᵐ[τ] rhs dom P p.z F ∧
      work S J ≤ 2*(budget dom K S A B + work S F) := by
  classical
  let p := fun g : Flux Ω S => Classical.choice
    (dom.heat (by norm_num : (0:ℝ) < 1) hS x (⇑g) (Lp.memLp g))
  let U (g : Flux Ω S) := rhs dom P (p g).z F
  have hu' (g : Flux Ω S) (hg : ‖g‖ ≤ 1) :
      Cost S (U g) (2*(budget dom K S A B + work S F)) := by
    obtain ⟨h₁,h₂⟩ := response_bounds dom hS hx g hg (p g)
    exact rhs_cost dom l ha hu hp h₁ h₂ hf
  let f := fun g : Flux Ω S =>
    if hg : ‖g‖ ≤ 1 then (hu' g hg).1.toLp (U g) else (0 : Flux Ω S)
  have he (g : Flux Ω S) (hg : ‖g‖ ≤ 1) : ⇑(f g) =ᵐ[τ] U g := by
    rw [show f g = _ from dite_eq_left hg]
    exact (hu' g hg).1.coeFn_toLp
  have hm (g : Flux Ω S) (hg : ‖g‖ ≤ 1) : ‖f g‖^2 ≤ 1 := by
    rw [← flux_norm]
    exact ((hu' g hg).congr (he g hg).symm).2.trans (by linarith only [hsmall,hw])
  have hd (g h : Flux Ω S) (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
      ‖f g-f h‖^2 ≤ 1/4 * ‖g-h‖^2 := by
    have hi := response_difference (F := F) dom l hS ha hb hu hp hx g h hg hh (p g) (p h)
    rw [← flux_distance]
    exact (hi.congr ((he g hg).sub (he h hh)).symm).2.trans
      (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))
  obtain ⟨g,hg,hg'⟩ := ball_fixed f hm hd
  have h := he g hg
  rw [hg'] at h
  exact ⟨⇑g,Lp.memLp g,p g,h,((hu' g hg).congr h.symm).2⟩

theorem correction_estimate (p : HeatPath 1 S x J) (hj : MemLp J 2 τ)
    (hw : work S J ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖p.z t‖^2 ≤ ‖x‖^2 + M :=
  (le_add_of_nonneg_right (work_nonneg _ _)).trans
    ((heat_energy p hj ht).trans (add_le_add le_rfl hw))

end SingleControl.Injection
