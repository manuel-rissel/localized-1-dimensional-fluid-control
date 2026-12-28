module
public import SingleControl.SeparatePhysical
public import SingleControl.HeightTopologyPair
import Mathlib.Tactic.Ring

/-! # The normal comparison velocity at equal inlet heights -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Comparison
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Separate SingleControl.HeightTopology
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {I : Set ℝ}
  (dom : Domain Ω Γ) {p : Densities c} {s x y t : ℝ}

def factor (q : Separate.Level I) (t : ℝ) : ℝ :=
  3 * t^2 * q.q t + t^3 * deriv q.q t

/-- The factor is common to every branch over the same height. -/
theorem trace_deriv (q : Separate.Level I) (p : Densities c) (s : ℝ) :
    deriv (q.data p) s = factor q (p.u s) * deriv p.u s := by
  have hf := (p.smooth_u.differentiable (by simp) s).hasDerivAt
  have hg := (q.smooth.differentiable (by simp) (p.u s)).hasDerivAt
  have hd : HasDerivAt (q.data p) _ s := (hf.pow 3).mul (hg.comp s hf)
  rw [hd.deriv]
  norm_num [factor]
  ring

/-- The minus sign in the physical field changes the inward component of
the rotated gradient into the outward component of the probe. -/
theorem normal (q : Separate.Level I) (p : Densities c) (hs : s ∈ Ioo 0 c.L) :
    ⟪vector (Separate.Z dom p q (c.ξ s)), c.n s⟫_ℝ =
      factor q (p.u s) * deriv p.u s := by
  have he : (streams dom p q ∘ c.ξ) =ᶠ[𝓝 s] q.data p :=
    (show EqOn (streams dom p q ∘ c.ξ) (q.data p) (Ioo 0 c.L)
      from (q.lift_spec dom p).2.1).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  rw [← trace_deriv, ← he.deriv_eq, ← physical_single]
  have hi := inward_Jgrad (f := streams dom p q) (q.lift dom p).smooth hs
  rw [← hi]
  change ⟪-Jgrad _ _, _⟫_ℝ = ⟪Jgrad _ _, -_⟫_ℝ
  rw [inner_neg_left,inner_neg_right]

theorem opposite (q : Separate.Level I) (ht : 0 < t) (hr : Regular p t)
    (hx : p.u x = t) (hy : p.u y = t) (hxy : x < y)
    (h : ∀ z, p.u z = t → z = x ∨ z = y) (hq : factor q t ≠ 0) :
    ⟪vector (Separate.Z dom p q (c.ξ x)), c.n x⟫_ℝ *
      ⟪vector (Separate.Z dom p q (c.ξ y)), c.n y⟫_ℝ < 0 := by
  obtain ⟨h₁,h₂⟩ := opposite_slopes ht hr hx hy hxy h
  rw [normal dom q p (positive_preimage p ht hx), normal dom q p (positive_preimage p ht hy), hx,hy,
    mul_mul_mul_comm, ← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hq) (mul_neg_of_pos_of_neg h₁ h₂)

/-- A nonnegative cutoff supported in any chosen positive height neighbourhood
can even give the prescribed order of the two signs. -/
theorem separating_level (ht : 0 < t) (hr : Regular p t)
    (hx : p.u x = t) (hy : p.u y = t) (hxy : x < y)
    (h : ∀ z, p.u z = t → z = x ∨ z = y) (hi : I ∈ 𝓝 t) :
    ∃ q : Separate.Level I, 0 < ⟪vector (Separate.Z dom p q (c.ξ x)), c.n x⟫_ℝ ∧
      ⟪vector (Separate.Z dom p q (c.ξ y)), c.n y⟫_ℝ < 0 := by
  obtain ⟨q,hq,hd⟩ := Separate.Level.prescribe hi 0
  obtain ⟨h₁,h₂⟩ := opposite_slopes ht hr hx hy hxy h
  have hp : 0 < factor q t := by
    rw [factor,hq,hd.deriv,mul_zero,add_zero,mul_one]
    exact mul_pos (by norm_num) (pow_pos ht _)
  refine ⟨q,?_⟩
  rw [normal dom q p (positive_preimage p ht hx), normal dom q p (positive_preimage p ht hy), hx,hy]
  exact ⟨mul_pos hp h₁,mul_neg_of_pos_of_neg hp h₂⟩

end SingleControl.Theorems.Comparison
