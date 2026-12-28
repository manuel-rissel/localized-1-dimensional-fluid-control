module
public import SingleControl.BracketLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excursions during a bracket step -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set Filter Real LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {K D E : Set Plane} {ψ φ χ : Plane → ℝ}
    (g : Extension.Flow K ψ) (h : Extension.Flow D φ) (q : Extension.Flow E χ)

theorem displacement (x : Plane) {t s : ℝ} (ht : |t| ≤ s) :
    dist (g.Φ t x) x ≤ s * g.bounded.choose := by
  have hd (r : ℝ) : HasDerivAt (fun a => g.Φ (t*a) x) (t • g.Z (g.Φ (t*r) x)) r := by
    have he : HasDerivAt (fun a => t*a) t r := by simpa using! ((hasDerivAt_id' r).const_mul t)
    exact (g.curve x (t*r)).scomp r he
  have he : ∀ r, ‖t • g.Z (g.Φ (t*r) x)‖ ≤ s * g.bounded.choose := by
    intro r
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht (g.bounded.choose_spec _) (norm_nonneg _) ((abs_nonneg _).trans ht)
  simpa only [mul_one,mul_zero,g.identity,dist_eq_norm] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => he r)

def extent := 2*(g.bounded.choose + h.bounded.choose)

def partialWord (x : Plane) (a b c d : ℝ) :=
  h.Φ d (g.Φ c (h.Φ b (g.Φ a x)))

theorem excursion (x : Plane) {a b c d s : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ s)
    (hc : |c| ≤ s) (hd : |d| ≤ s) :
    dist (partialWord g h x a b c d) x ≤ s * extent g h := by
  let y := g.Φ a x
  let z := h.Φ b y
  let w := g.Φ c z
  have h₁ := displacement g x ha
  have h₂ := displacement h y hb
  have h₃ := displacement g z hc
  have h₄ := displacement h w hd
  have hu := (dist_triangle4 (h.Φ d w) w z x).trans
    (add_le_add (add_le_add h₄ h₃) ((dist_triangle _ y _).trans (add_le_add h₂ h₁)))
  exact hu.trans_eq (by unfold extent; ring)

end SingleControl.Bracket
