module
public import SingleControl.ConeRamp

/-! # Constructing a smooth pulse by appending prescribed motions -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Transition

/-- A partially constructed pulse, ending at time a and level p. The
history is stable under appending later changes. The mean-zero condition
is imposed only upon return to level zero. -/
structure Stage (d : ℝ) (l a : ℕ → ℝ) (p : ℝ) (g : ℝ → ℝ → ℝ) where
  pulse : ℕ → ℝ → ℝ
  start : ∀ i, 1/2+(l i)^2 ≤ a i
  finish : ∀ i, a i ≤ 1
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pulse i)
  before : ∀ i, ∀ t : ℝ, t ≤ 1/2 → pulse i t = 0
  after : ∀ i, ∀ t : ℝ, a i ≤ t → pulse i t = 0
  margin : ∀ i, ∃ s : ℝ, s < 1 ∧ ∀ t : ℝ, s ≤ t → pulse i t = 0
  first : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, pulse i (1/2+(l i)^2*t) = -(d/(l i)^2) * ψ t
  level : ∀ i, primitive (pulse i) (a i) = p
  height : ∃ K : ℝ, ∀ i, ∀ t : ℝ, |primitive (pulse i) t| ≤ K
  bound : ∃ B : ℝ, ∀ i, ∀ t : ℝ, |factor d l i * pulse i t| ≤ B
  history : ∀ b : ℕ → ℝ → ℝ, (∀ i, ∀ t : ℝ, t ≤ a i → b i t = pulse i t) →
    History b l d a p g

namespace Stage

variable {d p : ℝ} {l a : ℕ → ℝ} {g : ℝ → ℝ → ℝ}

def beginRamp (hd : 0 < d) (hl : ∀ i, 0 < l i) (he : ∀ i, 1/2+(l i)^2 < 1) :
    Stage d l (fun i => 1/2+(l i)^2) (-d)
      (fun r x => if 0 < r then W r d x else 0) where
  pulse i := ramp (1/2) ((l i)^2) (-d)
  start := fun _ => le_rfl
  finish := fun i => (he i).le
  smooth := fun _ => ramp_smooth _ _ _
  before := fun i _ h => ramp_before (sq_pos_of_pos (hl i)) h
  after := fun i _ h => ramp_after (sq_pos_of_pos (hl i)) h
  margin := fun i => ⟨_,he i,fun _ h => ramp_after (sq_pos_of_pos (hl i)) h⟩
  first := by
    intro i t _
    rw [ramp_scale (sq_pos_of_pos (hl i)),neg_div]
  level := fun i => ramp_end (by norm_num) (sq_pos_of_pos (hl i)) le_rfl _
  height := by
    refine ⟨d,?_⟩
    intro i t
    rw [ramp_primitive (by norm_num) (sq_pos_of_pos (hl i)),abs_mul,abs_neg,abs_of_pos hd,
      abs_of_nonneg (P_range _).1]
    exact mul_le_of_le_one_right hd.le (P_range _).2
  bound := by
    obtain ⟨K,_,hK⟩ := ψ_bound
    refine ⟨K/d,?_⟩
    intro i t
    have h₁ := hl i
    have h₂ : factor d l i * ramp (1/2) ((l i)^2) (-d) t =
        ψ ((t-1/2)/(l i)^2)/d := by unfold factor ramp; field_simp
    rw [h₂,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right (hK _) hd.le
  history := fun _ _ => History.start

theorem time_nonneg (s : Stage d l a p g) (i : ℕ) : 0 ≤ a i :=
  (show 0 ≤ 1/2+(l i)^2 by positivity).trans (s.start i)

/-- Waiting for positive limiting time uses precisely the same pulse. -/
def wait (s : Stage d l a p g) {j : ℕ → ℝ} {t : ℝ}
    (hj : ∀ i, 0 < j i) (he : ∀ i, advance a j i ≤ 1)
    (ht : 0 < t) (hu : Tendsto (fun i => (j i)^2) atTop (𝓝 t)) :
    Stage d l (advance a j) p (fun r => heatStep (r*p) t (g r)) where
  pulse := s.pulse
  start := fun i => (s.start i).trans (le_add_of_nonneg_right (sq_nonneg _))
  finish := he
  smooth := s.smooth
  before := s.before
  after := fun i y hy => s.after i y ((le_add_of_nonneg_right (sq_nonneg _)).trans hy)
  margin := s.margin
  first := s.first
  level := by
    intro i
    rw [primitive_flat (s.smooth i).continuous
      (show a i ≤ advance a j i from le_add_of_nonneg_right (sq_nonneg _))
      (fun y hy => s.after i y hy.1),s.level]
  height := s.height
  bound := s.bound
  history := by
    intro b hb
    have h₀ (i : ℕ) (y : ℝ) (hy : y ≤ a i) : b i y = s.pulse i y :=
      hb i y (hy.trans (le_add_of_nonneg_right (sq_nonneg _)))
    refine History.wait (s.history b h₀) s.time_nonneg hj he ?_ ?_ ht hu
    · exact fun i => (primitive_congr (s.time_nonneg i) (fun y hy => h₀ i y hy.2)).trans (s.level i)
    · exact fun i y hy => (hb i y hy.2).trans (s.after i y hy.1)


def extended (s : Stage d l a p g) (q : ℝ) (i : ℕ) (t : ℝ) :=
  s.pulse i t + ramp (a i) (l i/2) (q-p) t

variable (s : Stage d l a p g) (q : ℝ) (hl : ∀ i, 0 < l i)
include hl

theorem past (i : ℕ) (t : ℝ) (h : t ≤ a i) : s.extended q i t = s.pulse i t := by
  rw [extended,ramp_before (half_pos (hl i)) h,add_zero]

omit hl in
theorem primitive_extended (i : ℕ) (t : ℝ) (h : a i ≤ t) :
    primitive (s.extended q i) t = p + primitive (ramp (a i) (l i/2) (q-p)) t := by
  rw [show s.extended q i = fun x => s.pulse i x + ramp (a i) (l i/2) (q-p) x from rfl,
    primitive_add (s.smooth i).continuous (ramp_smooth _ _ _).continuous,
    primitive_flat (s.smooth i).continuous h (fun y hy => s.after i y hy.1),s.level]

theorem attained (i : ℕ) : primitive (s.extended q i) (a i+l i) = q := by
  rw [s.primitive_extended q _ _ (le_add_of_nonneg_right (hl i).le),
    ramp_end (s.time_nonneg i) (half_pos (hl i)) (by linarith [hl i]),add_sub_cancel]

theorem ramp_bound (hd : 0 < d) (K : ℝ) (hK : ∀ x, |ψ x| ≤ K) (i : ℕ) (t : ℝ) :
    |factor d l i * ramp (a i) (l i/2) (q-p) t| ≤
      l i * (2 * |q-p| / d^2 * K) := by
  have h := hl i
  let y := (t-a i)/(l i/2)
  have h' : factor d l i * ramp (a i) (l i/2) (q-p) t =
      -(l i * (2 * (q-p) / d^2 * ψ y)) := by unfold factor ramp y; field_simp
  rw [h',abs_neg,abs_mul,abs_mul,abs_div,abs_mul,abs_of_pos h,
    abs_of_pos (sq_pos_of_pos hd),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hK _) (by positivity)) h.le

/-- Use half the allotted duration for the smooth motion. This reserves
a neighborhood of the last endpoint on which the pulse is zero. -/
def move (s : Stage d l a p g) (q : ℝ) (hd : 0 < d) (hl : ∀ i, 0 < l i)
    (ht : Tendsto l atTop (𝓝 0)) (he : ∀ i, a i+l i ≤ 1) :
    Stage d l (fun i => a i+l i) q (fun r => Change.cut (r*p) (r*q) (g r)) where
  pulse := s.extended q
  start := fun i => (s.start i).trans (le_add_of_nonneg_right (hl i).le)
  finish := he
  smooth := fun i => (s.smooth i).add (ramp_smooth _ _ _)
  before := by
    intro i t h
    rw [s.past q hl i t (h.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (s.start i))),s.before i t h]
  after := by
    intro i t h
    rw [extended,s.after i t (by linarith [hl i]),
      ramp_after (half_pos (hl i)) (by linarith [hl i]),add_zero]
  margin := by
    intro i
    refine ⟨a i+l i/2,by linarith [hl i,he i],?_⟩
    intro t h
    rw [extended,s.after i t (by linarith [hl i]),ramp_after (half_pos (hl i)) h,add_zero]
  first := by
    intro i t h
    rw [s.past q hl i _ ((add_le_add le_rfl
      (mul_le_of_le_one_right (sq_nonneg _) h.2)).trans (s.start i)),s.first i t h]
  level := s.attained q hl
  height := by
    obtain ⟨K,hK⟩ := s.height
    refine ⟨K + |q-p|,?_⟩
    intro i t
    rw [show s.extended q i = fun x => s.pulse i x + ramp (a i) (l i/2) (q-p) x from rfl,
      primitive_add (s.smooth i).continuous (ramp_smooth _ _ _).continuous,
      ramp_primitive (s.time_nonneg i) (half_pos (hl i))]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (P_range _).1]
    exact add_le_add (hK _ _) (mul_le_of_le_one_right (abs_nonneg _) (P_range _).2)
  bound := by
    obtain ⟨K,hK,hψ⟩ := ψ_bound
    obtain ⟨B,hB⟩ := s.bound
    refine ⟨B + 1 * (2 * |q-p| / d^2 * K),?_⟩
    intro i t
    rw [extended,mul_add]
    refine (abs_add_le _ _).trans (add_le_add (hB _ _) ((ramp_bound (a := a) q hl hd K hψ i t).trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith [he i,s.time_nonneg i]) (by positivity)
  history := by
    intro b hb
    have h₀ (i : ℕ) (t : ℝ) (h : t ≤ a i) : b i t = s.pulse i t :=
      (hb i t (h.trans (le_add_of_nonneg_right (hl i).le))).trans (s.past q hl i t h)
    let j := fun i => √(l i)
    have hj (i) : 0 < j i := sqrt_pos.mpr (hl i)
    have hj' : advance a j = (fun i => a i+l i) := by
      funext i
      simp only [advance,j,sq_sqrt (hl i).le]
    rw [← hj']
    refine History.move (s.history b h₀) s.time_nonneg hj ?_ ?_ ?_ ?_ ?_ ?_
    · rwa [hj']
    · exact fun i => (primitive_congr (s.time_nonneg i) (fun y hy => h₀ i y hy.2)).trans (s.level i)
    · rw [hj']
      exact fun i => (primitive_congr (add_nonneg (s.time_nonneg i) (hl i).le)
        (fun t h => hb i t h.2)).trans (s.attained q hl i)
    · rw [hj']
      intro i t h
      rw [primitive_congr ((s.time_nonneg i).trans h.1) (fun y hy => hb i y (hy.2.trans h.2)),
        s.primitive_extended q i t h.1]
      exact ramp_between (s.time_nonneg i) (half_pos (hl i)) _ _ _
    · rw [hj']
      intro ε hε
      obtain ⟨K,_,hψ⟩ := ψ_bound
      have hh := ht.mul_const (2 * |q-p| / d^2 * K)
      rw [zero_mul] at hh
      filter_upwards [hh.eventually_lt_const hε] with i hi
      intro t h
      rw [hb i t h.2,extended,s.after i t h.1,zero_add]
      exact (ramp_bound (a := a) q hl hd K hψ i t).trans hi.le
    · simpa only [sqrt_zero] using ht.sqrt


omit hl in
theorem finish_shape (s : Stage d l (fun _ => 1) 0 g) (i : ℕ) : Shape (s.pulse i) := by
  refine ⟨s.smooth i,?_,s.level i⟩
  obtain ⟨v,hv,h⟩ := s.margin i
  have hs : Function.support (s.pulse i) ⊆ Icc ((1:ℝ)/2) v := by
    intro x hx
    exact ⟨le_of_not_gt fun he => hx (s.before i x he.le),
      le_of_not_gt fun he => hx (h x he.le)⟩
  exact (closure_minimal hs isClosed_Icc).trans (fun _ hx =>
    ⟨(by norm_num : (0:ℝ)<1/2).trans_le hx.1,hx.2.trans_lt hv⟩)

theorem finish_first (s : Stage d l (fun _ => 1) 0 g) (i : ℕ) :
    First (s.pulse i) (1/2) d (l i) :=
  ⟨s.finish_shape i,by norm_num,hl i,s.start i,fun t h => s.before i t h.2,s.first i⟩

omit hl in
theorem wall_bound (s : Stage d l a p g) (R : ℝ) :
    ∃ U : ℝ, ∀ i, ∀ r : ℝ, |r| ≤ R → ∀ t ∈ Icc (0:ℝ) 1,
      Cell.wallPosition (s.pulse i) r t ≤ U := by
  obtain ⟨K,hK⟩ := s.height
  refine ⟨R*K,?_⟩
  intro i r hr t _
  apply (le_abs_self _).trans
  rw [Cell.wallPosition,abs_mul]
  exact mul_le_mul hr (hK i t) (abs_nonneg _) ((abs_nonneg _).trans hr)


end Stage
end Transition
end SingleControl.Cone
