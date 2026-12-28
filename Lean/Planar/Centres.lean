module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Rotations
public import Planar.Field

/-!
# Centres for the explicit profile

The three-vortex geometry in the flat chart centered on the largest vortex.
The two centres are exactly those of (2.1). A short rationally
parametrized arc suffices for the two rotations of the translation argument.
-/

@[expose] public section
noncomputable section
namespace Planar.Centres
open Set Metric Rotations

variable {a : ℝ}

/-- The seed centre in complex coordinates. The middle centre is a on
the real axis. -/
def p (a : ℝ) : ℂ := ⟨(Profile.p a).1, (Profile.p a).2⟩

theorem radius (ha : 0 < a) : ‖p a‖ = a := by
  have he : Complex.normSq (p a) = Profile.sq (Profile.p a) := by
    simp only [Complex.normSq_apply,p,Profile.sq,pow_two]
  rw [Complex.norm_def,he,Profile.p_radius,Real.sqrt_sq ha.le]

theorem distance (ha : 0 < a) : ‖p a - a‖ = a := by
  have he : Complex.normSq ((a : ℂ) - p a) = Profile.sq (Profile.c a - Profile.p a) := by
    simp only [Complex.normSq_apply,p,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Profile.sq,Profile.c,Prod.fst_sub,Prod.snd_sub,pow_two]
  rw [norm_sub_rev,Complex.norm_def,he,Profile.separation,Real.sqrt_sq ha.le]

/-- A section of the circle close to the seed. -/
def arc (a : ℝ) : Set ℂ := {d | ‖d‖ = a ∧ ‖d - p a‖ ≤ a/3}

def w (t : ℝ) : ℂ := 10 + t * Complex.I

private theorem re_w (t : ℝ) : (w t).re = 10 := by simp [w]

private theorem im_w (t : ℝ) : (w t).im = t := by simp [w]

private theorem lower (t : ℝ) : 10 ≤ ‖w t‖ := by
  rw [← re_w t]
  exact Complex.re_le_norm _

private theorem nonzero (t : ℝ) : w t ≠ 0 :=
  norm_pos_iff.mp (by linarith [lower t])

/-- The unit factor is the quotient of two conjugate numbers. -/
def path (a t : ℝ) : ℂ := p a * (w t / w (-t))

theorem path_continuous (a : ℝ) : Continuous (path a) := by
  have hw : Continuous w := by unfold w; fun_prop
  exact continuous_const.mul (hw.div (hw.comp continuous_neg) fun t => nonzero (-t))

theorem path_radius (ha : 0 < a) (t : ℝ) : ‖path a t‖ = a := by
  have he : ‖w t‖ = ‖w (-t)‖ := by
    simp only [Complex.norm_def,Complex.normSq_apply,re_w,im_w,neg_mul_neg]
  rw [path,norm_mul,norm_div,radius ha,he,div_self (norm_ne_zero_iff.mpr (nonzero _)),mul_one]

theorem path_start (a : ℝ) : path a 0 = p a := by
  rw [path,neg_zero,div_self (nonzero _),mul_one]

private theorem chord (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    ‖path a t - p a‖ * ‖w (-t)‖ = a * (2*t) := by
  have hv : (path a t - p a) * w (-t) = p a * (w t - w (-t)) := by
    rw [path,sub_mul,mul_assoc,div_mul_cancel₀ _ (nonzero _),mul_sub]
  have hw : ‖w t - w (-t)‖ = 2*t := by
    rw [Complex.norm_def,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      re_w,re_w,im_w,im_w,sub_self,zero_mul,zero_add,← pow_two,sub_neg_eq_add,
      ← two_mul,Real.sqrt_sq (by positivity)]
  rw [← norm_mul,hv,norm_mul,radius ha,hw]

/-- The chord never exceeds a third of the radius and the endpoint
chord is at least six times the small rotation scale a/160. -/
theorem path_arc (ha : 0 < a) :
    (∀ t ∈ Icc (0 : ℝ) 1, path a t ∈ arc a) ∧
    6 * (a/160) ≤ ‖path a 1 - p a‖ := by
  constructor
  · intro t ht
    refine ⟨path_radius ha t,?_⟩
    have h := mul_le_mul_of_nonneg_left (lower (-t)) (norm_nonneg (path a t - p a))
    rw [chord ha ht.1] at h
    linarith [mul_le_mul_of_nonneg_left ht.2 ha.le]
  · have h1 : ‖w (-1)‖ ≤ 11 := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [re_w,im_w]
      norm_num
    have h := mul_le_mul_of_nonneg_left h1 (norm_nonneg (path a 1 - p a))
    rw [chord ha zero_le_one] at h
    linarith

/-- The multiplier of the seed centre as the middle centre moves to d. -/
def moved (a : ℝ) (d : ℂ) : ℂ := (p a / a) * d

theorem rotation (ha : 0 < a) {d : ℂ} (hd : d ∈ arc a) :
    ‖d / a‖ = 1 ∧ d / a * a = d ∧ d / a * p a = moved a d := by
  refine ⟨?_,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne'),?_⟩
  · rw [norm_div,hd.1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_self ha.ne']
  · unfold moved
    ring

/-- Pairwise distances between the three centres of the rotated triple. The
strongest estimate uses the real part of the sum of the two initial
centres. -/
theorem distances (ha : 0 < a) {d : ℂ} (hd : d ∈ arc a) :
    2*(a/10) < ‖d - a‖ ∧ 2*(a/10) < ‖moved a d - a‖ ∧ ‖moved a d - d‖ = a := by
  have h₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₁ : ‖p a / a‖ = 1 := by
    rw [norm_div,radius ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_self ha.ne']
  have h₂ : ‖p a / a - 1‖ = 1 := by
    rw [div_sub_one h₀,norm_div,distance ha,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha,div_self ha.ne']
  have he : moved a (p a) - a = (p a / a - 1) * (p a + a) := by
    unfold moved
    rw [sub_mul,one_mul,mul_add,div_mul_cancel₀ _ h₀]
    ring
  have hfar : a/2 + a ≤ ‖moved a (p a) - a‖ := by
    rw [he,norm_mul,h₂,one_mul]
    have h := Complex.re_le_norm (p a + a)
    rw [Complex.add_re,Complex.ofReal_re] at h
    exact h
  have hclose : ‖moved a (p a) - moved a d‖ ≤ a/3 := by
    rw [moved,moved,← mul_sub,norm_mul,h₁,one_mul,norm_sub_rev]
    exact hd.2
  refine ⟨?_,?_,?_⟩
  · have h := norm_sub_le_norm_sub_add_norm_sub (p a) d a
    rw [distance ha,norm_sub_rev (p a) d] at h
    linarith [hd.2]
  · linarith [norm_sub_le_norm_sub_add_norm_sub (moved a (p a)) (moved a d) a]
  · rw [moved,← sub_one_mul,norm_mul,h₂,hd.1,one_mul]

/-- The enclosing radius-a/10 disks for the three summands of the rotated triple
are pairwise disjoint. This includes the much smaller moved seed. -/
def permitted (a : ℝ) : Set ℂ :=
  {d | ‖d‖ = a ∧
    Disjoint (closedBall d (a/10)) (closedBall (a : ℂ) (a/10)) ∧
    Disjoint (closedBall (moved a d) (a/10)) (closedBall (a : ℂ) (a/10)) ∧
    Disjoint (closedBall (moved a d) (a/10)) (closedBall d (a/10))}

theorem arc_permitted (ha : 0 < a) : arc a ⊆ permitted a := by
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := distances ha hd
  refine ⟨hd.1,closedBall_disjoint_closedBall ?_,closedBall_disjoint_closedBall ?_,
    closedBall_disjoint_closedBall ?_⟩ <;> rw [dist_eq_norm] <;> linarith

/-- The translation argument at the prescribed vortex scales. The last disk stays inside
the large rigid core and avoids even the closed seed disk of radius
a/160. The assumptions on U and copy describe the two applications
of the rotation rule to the physical fields. -/
theorem explicit_translation {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Submodule ℝ V} {A M : V} {U : ℂ → V} {copy : (ℂ → ℂ) → V}
    (ha : 0 < a) (hW : A + M + copy id ∈ E)
    (hU : ∀ u : ℂ, ‖u‖ = 1 → A + U u ∈ E)
    (hrule : RotationRule E (permitted a) (p a) (a/160)
      (fun d => U (d / a) - M) copy) :
    ∃ z₀ : ℂ, ‖z₀ - p a‖ = 7 * (a/160) ∧
      (∀ x : ℂ, ‖x - z₀‖ < 4 * (a/160) → ‖x‖ < 2*a ∧ a/160 < ‖x - p a‖) ∧
      ∀ z : ℂ, ‖z - z₀‖ < 3 * (a/160) →
        copy (fun x => x + (z - p a)) - copy id ∈ E := by
  obtain ⟨hc,he⟩ := path_arc ha
  obtain ⟨z₀,h₀,hz⟩ := translation_disk (U := fun d => U (d / a))
    (by positivity : 0 < a/160) (path_continuous a) hc (path_start a) he hW
    (fun d hd => hU _ (rotation ha hd).1) (fun d hd => hrule d (arc_permitted ha hd))
  refine ⟨z₀,h₀,?_,hz⟩
  intro x hx
  have h := norm_sub_le_norm_sub_add_norm_sub x z₀ (p a)
  have h' := norm_sub_le_norm_sub_add_norm_sub z₀ x (p a)
  rw [norm_sub_rev z₀ x] at h'
  have hn := norm_sub_norm_le x (p a)
  rw [radius ha] at hn
  constructor <;> linarith

end Planar.Centres
