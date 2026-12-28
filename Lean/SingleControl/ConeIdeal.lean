module
public import SingleControl.ConeFubini

/-! # The ideal program for independent Gaussian cuts -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace IdealCuts
open Transition Dirichlet

def time (ρ : ℝ) (n : ℕ) := (ρ^n)^2 / 2
def gap (ρ : ℝ) (n : ℕ) := time ρ n - time ρ (n+1)

variable {ρ D r s a : ℝ}

theorem time_pos (hp : 0 < ρ) (n : ℕ) : 0 < time ρ n := by unfold time; positivity

theorem time_radius (hp : 0 < ρ) (n : ℕ) : Kernel.radius (time ρ n) = ρ^n := by
  rw [Kernel.radius,time,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    sqrt_sq (pow_pos hp _).le]

theorem gap_eq (ρ : ℝ) (n : ℕ) :
    2 * gap ρ n = (ρ^n)^2 * (1-ρ^2) := by
  simp only [gap,time,pow_succ]
  ring

theorem gap_pos (hp : 0 < ρ) (hu : ρ < 1) (n : ℕ) : 0 < gap ρ n := by
  have h : 0 < 1-ρ^2 := by nlinarith
  have he := mul_pos (sq_pos_of_pos (pow_pos hp n)) h
  rw [← gap_eq] at he
  linarith

theorem gap_radius (hp : 0 < ρ) (n : ℕ) :
    Kernel.radius (gap ρ n) = ρ^n * √(1-ρ^2) := by
  rw [Kernel.radius,gap_eq,sqrt_mul (sq_nonneg _),sqrt_sq (pow_pos hp _).le]

theorem gap_small (hp : 0 < ρ) (hu : ρ < 1) (n : ℕ) :
    Kernel.radius (gap ρ n) ≤ 1 := by
  rw [gap_radius hp]
  exact (mul_le_of_le_one_right (pow_pos hp n).le
    (sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))).trans (pow_le_one₀ hp.le hu.le)

/-- Move to the specified threshold and back. -/
def slice (D ρ r e : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  Change.cut (r * (-(e*ρ^(n+1)))) (r * (-D))
    (Change.cut (r * (-D)) (r * (-(e*ρ^(n+1)))) f)

/-- Start at the first cut, and follow the rest of the finite program. -/
def follow (D ρ r : ℝ) : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => Change.cut (r * (-D)) (r * 0) f
  | e::es, f => follow D ρ r es (heatStep (r * (-D)) (gap ρ es.length)
      (slice D ρ r e es.length f))

def incoming (D r : ℝ) :=
  Change.cut (r * (-(1/D))) (r * (-D))
    (fun x => if 0 < r then W r (1/D) x else 0)

/-- Complete profile after opening the strip, applying the cuts and
returning the wall to zero. -/
def result (D ρ : ℝ) (es : List ℝ) (r : ℝ) :=
  follow D ρ r es (heatStep (r * (-D)) (time ρ es.length) (incoming D r))

theorem follow_script (hp : 0 < ρ) (hu : ρ < 1) (D : ℝ)
    (es : List ℝ) {g : ℝ → ℝ → ℝ} (h : Script (1/D) (time ρ es.length) (-D) g) :
    Script (1/D) (1/2) 0 (fun r => follow D ρ r es (g r)) := by
  induction es generalizing g with
  | nil =>
    have ht : time ρ ([] : List ℝ).length = 1/2 := by simp [time]
    rw [ht] at h
    exact h.move 0
  | cons e es ih =>
    let k := -(e*ρ^(es.length+1))
    have h' := ((h.move k).move (-D)).wait (gap_pos hp hu es.length)
    rw [List.length_cons,show time ρ (es.length+1) + gap ρ es.length = time ρ es.length
      by unfold gap; ring] at h'
    exact ih h'

theorem result_script (hp : 0 < ρ) (hu : ρ < 1) (D : ℝ) (es : List ℝ) :
    Script (1/D) (1/2) 0 (result D ρ es) := by
  have h := (Script.start (d := 1/D)).move (-D)
  have h' := h.wait (time_pos hp es.length)
  rw [zero_add] at h'
  exact follow_script hp hu D es h'

theorem survive_scaling {b s z v : ℝ} (ha : 0 < a) :
    survive b (a*s) z v = survive (b/a) s (z/a) (v/a) := by
  unfold survive
  simp only [← add_div,div_pos_iff_of_pos_right ha]
  split
  · congr 3
    by_cases hs : s = 0
    · simp [hs]
    field_simp
  · rfl

theorem evolve_scaling (ha : 0 < a) (b s z : ℝ) (G : ℝ → ℝ) :
    evolve b (a*s) (fun y => G (y/a)) z = evolve (b/a) s G (z/a) := by
  unfold evolve
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [survive_scaling ha,add_div,mul_assoc a s y,mul_div_cancel_left₀ _ ha.ne']


theorem dual_reflected (hp : 0 < ρ) (hu : ρ < 1) (D r : ℝ)
    (es : List ℝ) {f : ℝ → ℝ} (hf : FiniteMass f) (ht : 0 < s)
    (hs : Kernel.radius s ≤ 1) :
    (∫ x, heatStep (r * (-D)) s f x * reflected D ρ r es (x/ρ^es.length)) =
    ∫ y, f y * evolve (depth D ρ r es.length) (Kernel.radius s / ρ^es.length)
      (reflected D ρ r es) (y/ρ^es.length) := by
  let a := ρ^es.length
  have ha : 0 < a := pow_pos hp _
  let G := fun x => reflected D ρ r es (x/a)
  have hm : Measurable G := (reflected_measurable _ _ _ _).comp (measurable_id.div_const _)
  have h₀ := mass₁_nonneg
  have hA : 0 ≤ 1/a + es.length * mass₁ := by positivity
  have hb (x : ℝ) : |G x| ≤ (1/a + es.length * mass₁) * (|x|+1) := by
    have hρ : |ρ| ≤ 1 := by rw [abs_of_pos hp]; exact hu.le
    refine (reflected_bound hρ D r es (x/a)).trans ?_
    rw [abs_div,abs_of_pos ha,div_eq_mul_inv,one_div]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg es.length) h₀) (abs_nonneg x),
      (inv_pos.mpr ha)]
  rw [dual _ ht hs hf hm hA hb]
  apply integral_congr_ae
  filter_upwards with y
  have he := evolve_scaling ha (-(r * -D)) (Kernel.radius s / a) y (reflected D ρ r es)
  rw [mul_div_cancel₀ _ ha.ne',mul_neg,neg_neg] at he
  rw [mul_neg,neg_neg]
  exact congrArg (f y * ·) he

theorem slice_finite (D ρ r e : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : FiniteMass f) :
    FiniteMass (slice D ρ r e n f) := (hf.cut _ _).cut _ _

theorem slice_value (hp : 0 < ρ) (hu : ρ < 1) (hD : 1 ≤ D) (hr : 0 < r)
    {e : ℝ} (he : |e| ≤ 1) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    slice D ρ r e n f x = if -(e*r) < x/ρ^(n+1) then f x else 0 := by
  have hk : e*ρ^(n+1) ≤ D := by
    exact (mul_le_of_le_one_left (pow_pos hp _).le ((le_abs_self e).trans he)).trans
      ((pow_le_one₀ hp.le hu.le).trans hD)
  have hle := mul_le_mul_of_nonneg_left (neg_le_neg hk) hr.le
  have heq : -(e*r) < x/ρ^(n+1) ↔ r * (-(e*ρ^(n+1))) < x := by
    rw [lt_div_iff₀ (pow_pos hp _),show -(e*r)*ρ^(n+1) = r * (-(e*ρ^(n+1))) by ring]
  simp only [slice,Change.cut,max_eq_left hle,max_eq_right hle,heq]
  split <;> simp_all


/-- Duality transfers the complete list of moving-wall cuts to the payoff
with independent increments and reflected transition densities. -/
theorem follow_pairing (hp : 0 < ρ) (hu : ρ < 1) (hD : 1 ≤ D) (hr : 0 < r)
    (es : List ℝ) (he : ∀ e ∈ es, |e| ≤ 1)
    {f : ℝ → ℝ} (hf : FiniteMass f) :
    (∫ x in Ioi (0:ℝ), x * follow D ρ r es f x) =
      ∫ x, f x * reflected D ρ r es (x/ρ^es.length) := by
  induction es generalizing f with
  | nil =>
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    have hn := mul_nonpos_of_nonneg_of_nonpos hr.le (neg_nonpos.mpr (zero_le_one.trans hD))
    simp only [indicator,mem_Ioi,follow,Change.cut,mul_zero,max_eq_right hn,
      reflected,List.length_nil,pow_zero,div_one]
    by_cases hx : 0 < x
    · simp [hx,max_eq_left hx.le,mul_comm]
    · simp [hx,max_eq_right (not_lt.mp hx)]
  | cons e es ih =>
    have hg := gap_pos hp hu es.length
    have hg' := gap_small hp hu es.length
    have hi := slice_finite D ρ r e es.length hf
    rw [follow,ih (fun x hx => he _ (List.mem_cons_of_mem _ hx)) (hi.heat _ hg hg'),
      dual_reflected hp hu _ _ _ hi hg hg']
    apply integral_congr_ae
    filter_upwards with x
    have h₁ := he e (List.mem_cons_self ..)
    have h₂ : ρ * (x/ρ^(es.length+1)) = x/ρ^es.length := by rw [pow_succ]; field_simp
    rw [slice_value hp hu hD hr h₁,List.length_cons,reflected,h₂,gap_radius hp,
      mul_div_cancel_left₀ _ (pow_pos hp _).ne']
    split <;> simp

theorem follow_zero (D ρ r : ℝ) (es : List ℝ) : follow D ρ r es 0 = 0 := by
  induction es with
  | nil => funext x; simp [follow,Change.cut]
  | cons e es ih =>
    rw [follow]
    have hz : heatStep (r * -D) (gap ρ es.length) (slice D ρ r e es.length 0) = 0 := by
      funext x
      simp [heatStep,physical,Kernel.response,Kernel.odd,slice,Change.cut]
    rwa [hz]

theorem result_zero (D ρ : ℝ) (es : List ℝ) (hr : r ≤ 0) : result D ρ es r = 0 := by
  have hz : heatStep (r * -D) (time ρ es.length) (incoming D r) = 0 := by
    funext x
    simp [heatStep,physical,Kernel.response,Kernel.odd,incoming,Change.cut,hr.not_gt]
  rw [result,hz,follow_zero]

theorem incoming_eq (hD : 1 ≤ D) (hr : 0 < r) : incoming D r = W r (1/D) := by
  have hp := zero_lt_one.trans_le hD
  have hle := mul_le_mul_of_nonneg_left
    (neg_le_neg ((one_div_le_one_div_of_le zero_lt_one hD).trans (by simpa using hD :
      (1:ℝ)/1 ≤ D))) hr.le
  funext x
  rw [incoming,Change.cut,max_eq_left hle,ite_eq_left hr]
  split
  · rfl
  · rename_i hh
    rw [mul_neg] at hh
    exact (W_empty hr (by positivity) (not_lt.mp hh)).symm

theorem incoming_finite (hD : 1 ≤ D) (hr : 0 < r) : FiniteMass (incoming D r) := by
  rw [incoming_eq hD hr]
  have h := W_continuous r (1/D)
  have hp := zero_lt_one.trans_le hD
  have hs : HasCompactSupport (W r (1/D)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(r*(1/D))) (b := 0))
    intro x hx
    exact ⟨le_of_not_gt fun h => hx (W_empty hr (by positivity) h.le),
      le_of_not_gt fun h => hx (W_zero hr (by positivity) h.le)⟩
  exact ⟨h.measurable,h.integrable_of_hasCompactSupport hs,
    (h.abs.mul continuous_id.abs).integrable_of_hasCompactSupport (hs.abs.mul_right)⟩

theorem result_pairing (hp : 0 < ρ) (hu : ρ < 1) (hD : 1 ≤ D) (hr : 0 < r)
    (es : List ℝ) (he : ∀ e ∈ es, |e| ≤ 1) :
    (∫ x in Ioi (0:ℝ), x * result D ρ es r x) =
      ∫ y, W r (1/D) y * evolve (depth D ρ r es.length) 1
        (reflected D ρ r es) (y/ρ^es.length) := by
  have ht := time_pos hp es.length
  have hs : Kernel.radius (time ρ es.length) ≤ 1 := by
    rw [time_radius hp]
    exact pow_le_one₀ hp.le hu.le
  have hf := incoming_finite hD hr
  rw [result,follow_pairing hp hu hD hr es he (hf.heat _ ht hs),
    dual_reflected hp hu _ _ _ hf ht hs,incoming_eq hD hr,time_radius hp,
    div_self (pow_pos hp _).ne']


end IdealCuts
end SingleControl.Cone
