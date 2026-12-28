module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationPlane
public import ControlFoundations.CircularReduction
public import ControlFoundations.RadialKernel

/-!
# Separation of the moving and stationary vortices

In the Euclidean coordinates of the torus chart, the initial centers and
the origin form an equilateral triangle. Its rotation by a sixth of a turn
determines the position of the small vortex of the second background.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.RotationDistances
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic LensRotation
open RotationPlane CircularReduction
abbrev Plane := ℝ × ℝ

theorem rot_norm (u : Circle) (p : Plane) : ‖E (rotation u p)‖ = ‖E p‖ := by
  rw [E_rotation,norm_mul,Circle.norm_coe,one_mul]

theorem norm_anchor {a : ℝ} (ha : 0 < a) (t : ℝ) : ‖E (anchor a t)‖ = a := by
  rw [anchor,rot_norm]
  have h : ‖E (Profiles.anchor a)‖^2 = a^2 := by
    rw [norm_E_sq]
    change a^2 + (0 : ℝ)^2 = a^2
    ring
  nlinarith [norm_nonneg (E (Profiles.anchor a))]

theorem norm_center {a : ℝ} (ha : 0 < a) (t : ℝ) : ‖E (center a t)‖ = a := by
  rw [center,rot_norm]
  have h : ‖E (Profiles.seedCenter a)‖^2 = a^2 := by
    rw [norm_E_sq]
    change (a/2)^2 + (a*Real.sqrt 3/2)^2 = a^2
    rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  nlinarith [norm_nonneg (E (Profiles.seedCenter a))]

private def ζ : ℂ := ⟨1/2, Real.sqrt 3/2⟩

private theorem zeta_sq : ζ*ζ = ζ-1 := by
  apply Complex.ext <;> simp [ζ,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem factor (a t : ℝ) : E (center a t) = ζ * E (anchor a t) := by
  have h : E (Profiles.seedCenter a) = ζ * E (Profiles.anchor a) := by
    apply Complex.ext <;> simp [ζ,Profiles.seedCenter,Profiles.anchor,E,
      Complex.mul_re,Complex.mul_im] <;> ring
  rw [center,anchor,E_rotation,E_rotation,h]
  ring

private theorem norm_zeta : ‖ζ‖ = 1 := by
  have h := norm_center (by norm_num : (0:ℝ)<1) 0
  rw [factor,norm_mul,norm_anchor (by norm_num),mul_one] at h
  exact h

private theorem lower {a : ℝ} (ha : 0<a) (t : ℝ) {w : ℂ} (h : 1/2 ≤ |w.re|) :
    a/2 ≤ ‖w * E (anchor a t)‖ := by
  rw [norm_mul,norm_anchor ha]
  have hw := h.trans (Complex.abs_re_le_norm w)
  nlinarith

private theorem dist_pos {a : ℝ} (ha : 0<a) (t : ℝ) :
    a/2 ≤ ‖E (anchor a t - center a t)‖ := by
  rw [map_sub,factor,← one_sub_mul]
  apply lower ha
  norm_num [ζ]

private theorem dist_neg {a : ℝ} (ha : 0<a) (t : ℝ) :
    a/2 ≤ ‖E (-anchor a t - center a t)‖ := by
  rw [map_sub,map_neg,factor,show ∀ z : ℂ, -z-ζ*z = (-1-ζ)*z by intro z; ring]
  apply lower ha
  norm_num [ζ]

theorem anchor_center_dist {a : ℝ} (ha : 0<a) (β:ℝ) :
    a/3 < ‖E (anchor a β - center a β)‖ :=
  lt_of_lt_of_le (by linarith : a/3 < a/2) (dist_pos ha β)

private theorem size_bounds {a : ℝ} (ha : 0<a) (t : ℝ) :
    ‖anchor a t‖ ≤ a ∧ ‖center a t‖ ≤ a ∧
    a ≤ ‖anchor a t - -anchor a t‖ ∧
    a/4 ≤ ‖anchor a t - center a t‖ ∧ a/4 ≤ ‖-anchor a t - center a t‖ := by
  refine ⟨(norm_E _).trans_eq (norm_anchor ha t), (norm_E _).trans_eq (norm_center ha t), ?_, ?_, ?_⟩
  · have h : ‖E (anchor a t - -anchor a t)‖ = 2*a := by
      rw [map_sub,map_neg,sub_neg_eq_add,← two_mul,norm_mul,norm_anchor ha]
      norm_num
    linarith [Geometry.complex_norm_le_two (anchor a t - -anchor a t)]
  · linarith [Geometry.complex_norm_le_two (anchor a t - center a t),dist_pos ha t]
  · linarith [Geometry.complex_norm_le_two (-anchor a t - center a t),dist_neg ha t]

open PhysicalAffineReference

theorem rotated_stationary (m : ℕ) {a : ℝ} (ha : 0<a) (hasmall : a < 1/10) (t : ℝ) :
    selfConvection m (Profiles.composite (show 0<a/50 by positivity)
      (show 0<a/1000 by positivity) (anchor a t) (center a t)) (smooth _) (periodic _) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := size_bounds ha t
  apply Stationarity.composite_stationary_of_separated (B := 2*a) <;> linarith

theorem rotated_kernel (m : ℕ) {a : ℝ} (ha : 0<a) (hasmall : a < 1/10) (t : ℝ) :
    projectedMixed m (Profiles.composite (show 0<a/50 by positivity)
      (show 0<a/1000 by positivity) (anchor a t) (center a t))
      (laplacian (Profiles.composite (show 0<a/50 by positivity)
      (show 0<a/1000 by positivity) (anchor a t) (center a t)))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := size_bounds ha t
  apply RadialKernel.composite_kernel_of_separated (B := 2*a) <;> linarith

private theorem near_lower {a : ℝ} {x y z : ℂ}
    (h : a/2 ≤ ‖x-y‖) (he : ‖z-y‖ < a/50) : a/3 < ‖x-z‖ := by
  have ht := dist_triangle x z y
  simp only [dist_eq_norm] at ht
  linarith [norm_nonneg (z-y)]

private theorem lower_both {a : ℝ} (ha : 0<a) (t : ℝ)
    {c : Plane} (hc : c ∈ ({anchor a t, -anchor a t} : Set Plane)) :
    a/2 ≤ ‖E c - E (center a t)‖ ∧ a/2 ≤ ‖E c - (-E (center a t))‖ ∧
    a/2 ≤ ‖E c - (E (center a t)-E (anchor a t))‖ := by
  have hp := dist_pos ha t
  have hn := dist_neg ha t
  rw [map_sub] at hp
  rw [map_sub,map_neg] at hn
  have aux : ∀ x y : ℂ, ‖x- -y‖ = ‖-x-y‖ := by
    intro x y
    rw [← norm_neg (x- -y),show -(x- -y) = -x-y by ring]
  rw [aux]
  rcases Set.mem_insert_iff.mp hc with rfl | hc
  · refine ⟨hp,hn,?_⟩
    rw [factor,show ∀ z : ℂ, z-(ζ*z-z) = (2-ζ)*z by intro z; ring]
    apply lower ha
    norm_num [ζ]
  · obtain rfl := Set.mem_singleton_iff.mp hc
    rw [map_neg,neg_neg]
    refine ⟨hn,hp,?_⟩
    rw [show ∀ x y : ℂ, -x-(y-x) = -y by intros; ring,norm_neg,norm_center ha]
    linarith

/-- The fixed medium vortex lies outside both supports of the auxiliary
background. The same estimate also covers reflected centers. -/
theorem separated_bg {a : ℝ} (ha : 0<a) (t : ℝ) (q : Plane)
    (hq : ‖E q‖=a) (hq' : ‖E (q-center a t)‖ < a/50) :
    ∃ β:ℝ, anchor a β = q ∧ (∀ c ∈ ({anchor a t, -anchor a t} : Set Plane),
      a/3 < ‖E (c-q)‖ ∧ a/3 < ‖E (c-(-q))‖ ∧ a/3 < ‖E (c-center a β)‖) := by
  have h0 := norm_anchor ha 0
  rw [anchor_zero] at h0
  obtain ⟨u,hu⟩ := Geometry.exists_turn (q:=0) (z:=E (Profiles.anchor a)) (w:=E q)
    (by rw [sub_zero,sub_zero,h0,hq])
  obtain ⟨β,rfl⟩ := Circle.exp_surjective u
  have hβ : anchor a β = q := by
    apply E.injective
    rw [anchor,E_rotation]
    simpa only [Geometry.turn,zero_add,sub_zero] using hu
  rw [map_sub] at hq'
  have hcenter : ‖E (center a β) - (E (center a t)-E (anchor a t))‖ < a/50 := by
    have eq : E (center a t)-E (anchor a t) = ζ * E (center a t) := by
      rw [factor,← mul_assoc,zeta_sq]
      ring
    rw [eq,factor a β,hβ,← mul_sub,norm_mul,norm_zeta,one_mul]
    exact hq'
  refine ⟨β,hβ,?_⟩
  intro c hc
  obtain ⟨h₁,h₂,h₃⟩ := lower_both ha t hc
  simp only [map_sub,map_neg]
  refine ⟨near_lower h₁ hq', near_lower h₂ ?_, near_lower h₃ hcenter⟩
  rw [show ∀ x y : ℂ, -x- -y = -(x-y) by intros; ring,norm_neg]
  exact hq'

end ControlFoundations.RotationDistances
