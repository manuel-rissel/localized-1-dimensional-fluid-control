module

public import SingleControl.PulseSmooth
public import SingleControl.PulseSource
public import SingleControl.PulseMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Differences of the half-line equation

Mixed divided differences satisfy the equation with homogeneous boundary
data. The source is an explicit commutator of one lower order. The
two-point estimate controls both the solution and its normal derivative.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Difference
open Set Real

lemma continuous_iter {X : Type*} [TopologicalSpace X] {f : ℝ → X → ℝ}
    (hc : ∀ r, Continuous (f r)) (l : List ℝ) (r : ℝ) :
    Continuous (fun x => iter l (fun q => f q x) r) := by
  induction l generalizing r with
  | nil => exact hc r
  | cons h l ih => exact ((ih (r+h)).sub (ih r)).div_const h

lemma derivative_iter {x : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt (f r) (g r) x) (l : List ℝ) (r : ℝ) :
    HasDerivAt (fun y => iter l (fun q => f q y) r) (iter l g r) x := by
  induction l generalizing r with
  | nil => exact hd r
  | cons h l ih => exact ((ih (r+h)).fun_sub (ih r)).div_const h

lemma defect (l : List ℝ) (a r : ℝ) (f g : ℝ → ℝ) :
    iter l f r - iter l (fun q => f q - q*a*g q) r - r*a*iter l g r =
    a * (iter l (fun q => q * g q) r - r * iter l g r) := by
  have he : (fun q => f q - q*a*g q) = (fun q => f q + (-a)*(q*g q)) := by
    funext q
    ring
  rw [he,iter_add,iter_const_mul]
  ring

variable {b : ℝ → ℝ} (c : ∀ r, Cell b r)

def U (l : List ℝ) (r t z : ℝ) : ℝ := iter l (fun q => (c q).H t z) r
def Z (l : List ℝ) (r t z : ℝ) : ℝ := iter l (fun q => (c q).Hz t z) r

lemma tail (l : List ℝ) (r : ℝ) : ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
    |U c l r t z| ≤ C * exp (-z) := by
  induction l generalizing r with
  | nil => exact ⟨(c r).C,fun t ht z hz => ((c r).decay t ht z hz).1⟩
  | cons h l ih =>
    obtain ⟨C,hC⟩ := ih (r+h)
    obtain ⟨D,hD⟩ := ih r
    refine ⟨(C+D)/|h|,fun t ht z hz => ?_⟩
    change |(U c l (r+h) t z - U c l r t z)/h| ≤ _
    rw [abs_div,div_mul_eq_mul_div,add_mul]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hC t ht z hz)
      (hD t ht z hz))) (abs_nonneg _)

theorem source {B R C r h : ℝ} {l : List ℝ} (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : |r| ≤ R) (hs : small (h::l))
    (hprev : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      bound (fun q => (c q).Hz t z) l.length (R+1) (C * exp (-z))) :
    Source (U c (h::l) r) (Z c (h::l) r) (fun t => r * b t)
      (B * ((l.length:ℝ)+1) * C) where
  nn := by positivity
  cont := continuous_iter (f := fun q => Function.uncurry (c q).H)
    (fun q => (c q).cont) _ _
  contZ := continuous_iter (f := fun q => Function.uncurry (c q).Hz)
    (fun q => (c q).contZ) _ _
  init z hz := by
    simp only [U,iter,delta,fun q => (c q).init z hz,iter_const l 0 (r+h) r,sub_self,zero_div]
  wall t ht := by
    simp only [U,iter,delta,fun q => (c q).wall t ht,iter_const l (b t) (r+h) r,sub_self,zero_div]
  tail := tail c _ _
  space t ht z hz := derivative_iter (f := fun q => (c q).H t)
    (g := fun q => (c q).Hz t z)
    (fun q => (c q).space t (Ioo_subset_Icc_self ht) z hz) _ _
  pde t ht z hz := by
    have ht' := Ioo_subset_Icc_self ht
    have hd := derivative_iter (f := fun q v => (c q).H v z)
      (g := fun q => (c q).Ht t z) (fun q => (c q).time t ht z hz) (h::l) r
    have he := derivative_iter (f := fun q => (c q).Hz t)
      (g := fun q => (c q).Ht t z - q*b t*(c q).Hz t z)
      (fun q => (c q).pde t ht' z hz) (h::l) r
    refine ⟨_,_,hd,he,?_⟩
    unfold Z
    rw [defect,abs_mul]
    have hcomm := commutator (h::l) hs
      (by simpa using hprev t ht' z hz.le :
        bound (fun q => (c q).Hz t z) ((h::l).length-1) (R+1) (C * exp (-z)))
      (by positivity) hr
    refine (mul_le_mul (hb t ht') hcomm (abs_nonneg _) hB).trans_eq ?_
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- Uniform weighted bounds of every difference order, independent of the increments. -/
theorem bounds (hsm : ContDiff ℝ (⊤ : ℕ∞) b) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      bound (fun q => (c q).H t z) n R (C * exp (-z)) ∧
      bound (fun q => (c q).Hz t z) n R (C * exp (-z)) := by
  induction n generalizing R with
  | zero =>
    obtain ⟨K,hK,hh⟩ := Cell.bounded_parameters hsm hR
    refine ⟨K,hK,fun t ht z hz => ⟨?_,?_⟩⟩
    · intro l hl _ r hr
      rw [List.length_eq_zero_iff.mp hl]
      exact (hh r hr (c r) t ht z hz).1
    · intro l hl _ r hr
      rw [List.length_eq_zero_iff.mp hl]
      exact (hh r hr (c r) t ht z hz).2
  | succ n ih =>
    obtain ⟨C,hC,hprev⟩ := ih (R := R+1) (by positivity)
    obtain ⟨B,hb'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hsm.continuous.continuousOn
    have hB := (norm_nonneg _).trans (hb' 0 ⟨le_rfl,zero_le_one⟩)
    have hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B := by simpa using hb'
    let k := R*B+2
    let F := B * (n+1) * C
    have hk : 2 ≤ k := by unfold k; nlinarith
    have hF : 0 ≤ F := by unfold F; positivity
    have hboth (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) (hz : 0 ≤ z)
        (m : List ℝ) (hm : m.length = n+1) (hs : small m) (r : ℝ) (hr : |r| ≤ R) :
        |U c m r t z| ≤ F * exp k * exp (-z) ∧
        |Z c m r t z| ≤ k * (2*F) * exp k * exp (-z) := by
      cases m with
      | nil => simp at hm
      | cons h l =>
        have hl : l.length = n := by simpa using hm
        have hp : Source (U c (h::l) r) (Z c (h::l) r) (fun s => r*b s) F := by
          unfold F
          rw [← hl]
          exact source c hb hB hC hr hs (fun s hs' y hy => by
            rw [hl]
            exact (hprev s hs' y hy).2)
        have ha : ∀ v ∈ Ioo (0:ℝ) 1, |r*b v| ≤ k-2 := by
          intro v hv
          rw [abs_mul]
          exact (mul_le_mul hr (hb _ (Ioo_subset_Icc_self hv)) (abs_nonneg _) hR).trans_eq
            (by unfold k; ring)
        exact ⟨hp.value hk ha ht hz,hp.gradient hk ha ht hz⟩
    have hk₀ : 0 ≤ k := by linarith
    refine ⟨max (F*exp k) (k*(2*F)*exp k),by positivity,fun t ht z hz => ⟨?_,?_⟩⟩
    · intro l hl hs r hr
      exact (hboth t ht z hz l hl hs r hr).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    · intro l hl hs r hr
      exact (hboth t ht z hz l hl hs r hr).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

end SingleControl.Pulse.Difference
