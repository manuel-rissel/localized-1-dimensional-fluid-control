module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationDistances
public import ControlFoundations.RotationEquations
public import FlowAnalysis.MixedLinearity

/-!
# Rotating a cluster past a separated copy

An open interval about π/6 moves both vortex centers a fixed
distance from the initial pair. The estimate is uniform in the common
rotation. It eliminates the mixed Euler stress and both viscous cross terms.
Only the increments π/6 and π/6 + 1/100 will be needed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open RotationPlane RotationDistances CircularReduction RotationEquations RadialKernel
open scoped Topology

set_option maxHeartbeats 1000000

/-- Chordal neighborhood of the angular increment π/6. -/
def AngularGap (β : ℝ) : Prop :=
  ‖(Circle.exp β : ℂ) - (Circle.exp (Real.pi / 6) : ℂ)‖ < 1/20

/-- The medium center and the small center. -/
def cluster (a t : ℝ) : Set (ℝ × ℝ) := {anchor a t, center a t}

private def ζ : ℂ := ⟨1/2, Real.sqrt 3/2⟩

private theorem center_factor (a t : ℝ) : E (center a t) = ζ * E (anchor a t) := by
  have h : E (Profiles.seedCenter a) = ζ * E (Profiles.anchor a) := by
    apply Complex.ext <;> simp [ζ,Profiles.seedCenter,Profiles.anchor,E,
      Complex.mul_re,Complex.mul_im] <;> ring
  rw [CircularReduction.center,anchor,E_rotation,E_rotation,h]
  ring

theorem center_eq_of_anchor_eq {a t s : ℝ} (h : anchor a t = anchor a s) :
    center a t = center a s := by
  apply E.injective
  rw [center_factor a t,center_factor a s,h]

private theorem cluster_factor {a t : ℝ} {x : ℝ × ℝ} (hx : x ∈ cluster a t) :
    ∃ u ∈ ({1,ζ} : Set ℂ), ‖u‖ = 1 ∧ E x = u * E (anchor a t) := by
  simp only [cluster,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact ⟨1, by simp, norm_one, by rw [one_mul]⟩
  · have h := norm_center (by norm_num : (0:ℝ)<1) 0
    rw [center_factor,norm_mul,norm_anchor (by norm_num),mul_one] at h
    exact ⟨ζ, by simp, h, center_factor a t⟩

private theorem minimum_chord {u v : ℂ} (hu : u ∈ ({1,ζ} : Set ℂ))
    (hv : v ∈ ({1,ζ} : Set ℂ)) :
    1/2 ≤ ‖u - (Circle.exp (Real.pi/6) : ℂ) * v‖ := by
  let ρ := (Circle.exp (Real.pi/6) : ℂ)
  have hρ : ρ = ⟨Real.sqrt 3/2,1/2⟩ := by
    apply Complex.ext <;> simp only [ρ,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Real.cos_pi_div_six,Real.sin_pi_div_six]
  have hζ : ρ * ζ = Complex.I := by
    rw [hρ]
    apply Complex.ext <;> simp [ζ,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₁ (w : ℂ) (hw : 1/2 ≤ |w.im|) : 1/2 ≤ ‖w‖ :=
    hw.trans (Complex.abs_im_le_norm w)
  have h₂ (w : ℂ) (hw : 1/2 ≤ |w.re|) : 1/2 ≤ ‖w‖ :=
    hw.trans (Complex.abs_re_le_norm w)
  change 1/2 ≤ ‖u - ρ * v‖
  simp only [mem_insert_iff,mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · apply h₁; norm_num [hρ]
  · rw [hζ]; apply h₁; norm_num
  · have hsq : ρ * ρ = ζ := by
      rw [hρ]
      apply Complex.ext <;> simp [ζ,Complex.mul_re,Complex.mul_im] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [← hsq, mul_one, ← mul_sub_one, norm_mul,
      show ‖ρ‖ = 1 from Circle.norm_coe _,one_mul]
    apply h₁; norm_num [hρ]
  · rw [hζ]; apply h₂; norm_num [ζ]

/-- Cross-center separation uniform over the starting phase. -/
theorem gap_separates {a : ℝ} (ha : 0<a) (t β : ℝ) (hg : AngularGap β)
    (x : ℝ × ℝ) (hx : x ∈ cluster a t) (y : ℝ × ℝ) (hy : y ∈ cluster a (t+β)) :
    9*a/20 < ‖E (x-y)‖ := by
  obtain ⟨u,hu,_,hux⟩ := cluster_factor hx
  obtain ⟨v,hv,hv',hvy⟩ := cluster_factor hy
  have htri := dist_triangle u ((Circle.exp β : ℂ) * v) ((Circle.exp (Real.pi/6) : ℂ) * v)
  simp only [dist_eq_norm,← sub_mul,norm_mul,hv',mul_one] at htri
  have h : 9/20 < ‖u - (Circle.exp β : ℂ)*v‖ := by
    unfold AngularGap at hg
    linarith [minimum_chord hu hv]
  have he : E (anchor a (t+β)) = (Circle.exp β : ℂ)* E (anchor a t) := by
    rw [anchor,anchor,E_rotation,E_rotation,Circle.exp_add,Circle.coe_mul]
    ring
  rw [map_sub,hux,hvy,he,show ∀ z : ℂ, u*z - v*((Circle.exp β : ℂ)*z) =
      (u - (Circle.exp β : ℂ)*v)*z by intro z;ring,norm_mul,norm_anchor ha]
  linarith [mul_lt_mul_of_pos_right h ha]


private def Cross (m : ℕ) (u v : SmoothField) : Prop :=
  mixed m u v = 0 ∧ mixedA m u v = 0 ∧ mixedA m v u = 0

private theorem Cross.swap {m : ℕ} {u v : SmoothField} (h : Cross m u v) : Cross m v u := by
  have hc : mixed m v u = mixed m u v :=
    MixedLinearity.projectedMixed_comm m v u (smooth _) (smooth _) (periodic _) (periodic _)
  exact ⟨hc.trans h.1,h.2.2,h.2.1⟩

private theorem Cross.combine {m : ℕ} {u v w : SmoothField}
    (h : Cross m u v) (h' : Cross m u w) : Cross m u (v+w) := by
  refine ⟨?_,?_,?_⟩
  · rw [mixed_add,h.1,h'.1,add_zero]
  · rw [mixedA_add_right,h.2.1,h'.2.1,add_zero]
  · rw [mixedA_add_left,h.2.2,h'.2.2,add_zero]

private theorem cross_packets {m : ℕ} {u v : SmoothField} {c d : ℝ × ℝ} {r s B : ℝ}
    (U : Packet u c r B) (V : Packet v d s B) (hB : 2*B < 1) (hsep : r+s < ‖c-d‖) :
    Cross m u v := by
  refine ⟨?_,U.mixedA_pair_zero V m hB hsep⟩
  apply Stationarity.projectedMixed_eq_zero_of_stress m u v U.solenoidal V.solenoidal
  rw [U.periodic_value,V.periodic_value]
  exact Stationarity.mixedStress_periodize_eq_zero zero_lt_one hB U.global_bound V.global_bound
    (Stationarity.disjoint_of_separated U.support_ball V.support_ball hsep)

/-- Two separated pairs of vortices have no Euler or viscous
cross terms. The center bound also excludes other periodic copies. -/
theorem cross_composites (n : ℕ) {a : ℝ} (ha : 0<a) (hs : a<1/10)
    (c d q b : ℝ × ℝ)
    (hc : ‖c‖ ≤ 3*a/2) (hd : ‖d‖ ≤ 3*a/2) (hq : ‖q‖ ≤ 3*a/2) (hb : ‖b‖ ≤ 3*a/2)
    (hsep : ∀ x ∈ ({c,d} : Set (ℝ × ℝ)), ∀ y ∈ ({q,b} : Set (ℝ × ℝ)), a/5 < ‖x-y‖) :
    mixed n (moving ha c d) (moving ha q b) = 0 ∧
    mixedA n (moving ha c d) (moving ha q b) = 0 ∧
    mixedA n (moving ha q b) (moving ha c d) = 0 := by
  have hB : 2*(2*a) < 1 := by linarith
  have h₁ : 0 < a/50 := by positivity
  have h₂ : 0 < a/1000 := by positivity
  have haux (x : ℝ × ℝ) (hx : x ∈ ({c,d} : Set (ℝ × ℝ))) (u : SmoothField)
      (r : ℝ) (hr : r ≤ a/10) (U : Packet u x r (2*a)) :
      Cross n u (moving ha q b) := by
    apply Cross.combine
    · exact cross_packets U (large_packet h₁ q (by linarith)) hB
        (by linarith [hsep x hx q (by simp)])
    · exact cross_packets U (seed_packet h₂ b (by linarith)) hB
        (by linarith [hsep x hx b (by simp)])
  change Cross n (moving ha c d) (moving ha q b)
  apply Cross.swap
  apply Cross.combine
  · exact (haux c (by simp) _ (5*(a/50)) (by linarith) (large_packet h₁ c (by linarith))).swap
  · exact (haux d (by simp) _ (a/1000) (by linarith) (seed_packet h₂ d (by linarith))).swap

private theorem cross_gap (n : ℕ) {a : ℝ} (ha : 0<a) (hs : a<1/10)
    (t β : ℝ) (hg : AngularGap β) :
    Cross n (moving ha (anchor a t) (center a t))
      (moving ha (anchor a (t+β)) (center a (t+β))) := by
  apply cross_composites n ha hs
  · linarith [norm_E (anchor a t), norm_anchor ha t]
  · linarith [norm_E (center a t), norm_center ha t]
  · linarith [norm_E (anchor a (t+β)), norm_anchor ha (t+β)]
  · linarith [norm_E (center a (t+β)), norm_center ha (t+β)]
  · intro x hx y hy
    have he : ‖E (x-y)‖ ≤ 2*‖x-y‖ := Geometry.complex_norm_le_two (x-y)
    linarith [gap_separates ha t β hg x hx y hy]

theorem mixed_gap (n : ℕ) {a : ℝ} (ha : 0<a) (hs : a<1/10)
    (t β : ℝ) (hg : AngularGap β) :
    mixed n (moving ha (anchor a t) (center a t))
      (moving ha (anchor a (t+β)) (center a (t+β))) = 0 :=
  (cross_gap n ha hs t β hg).1

theorem kernel_gap (n : ℕ) {a : ℝ} (ha : 0<a) (hs : a<1/10)
    (t β : ℝ) (hg : AngularGap β) :
    mixedA n (moving ha (anchor a t) (center a t))
      (moving ha (anchor a (t+β)) (center a (t+β))) = 0 ∧
    mixedA n (moving ha (anchor a (t+β)) (center a (t+β)))
      (moving ha (anchor a t) (center a t)) = 0 :=
  (cross_gap n ha hs t β hg).2

end ControlFoundations.ScalarForcing
