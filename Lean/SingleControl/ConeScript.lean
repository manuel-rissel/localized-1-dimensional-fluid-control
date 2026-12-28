module
public import SingleControl.ConeStage

/-! # Realizing a finite ideal program by smooth pulse families -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Transition

/-- A schedule of ideal instantaneous changes and positive waiting
times. The first index records elapsed free time. -/
inductive Script (d : ℝ) : ℝ → ℝ → (ℝ → ℝ → ℝ) → Prop
  | start : Script d 0 (-d) (fun r x => if 0 < r then W r d x else 0)
  | wait {T p t : ℝ} {g : ℝ → ℝ → ℝ} (prev : Script d T p g) (ht : 0 < t) :
    Script d (T+t) p (fun r => heatStep (r*p) t (g r))
  | move {T p : ℝ} {g : ℝ → ℝ → ℝ} (prev : Script d T p g) (q : ℝ) :
    Script d T q (fun r => Change.cut (r*p) (r*q) (g r))

namespace Script

def clock (n : ℕ) (l h : ℕ → ℝ) (T : ℝ) (i : ℕ) := 1/2 + (l i)^2 + n*l i + h i*T

variable {d T p : ℝ} {g : ℝ → ℝ → ℝ}

theorem stages (s : Script d T p g) (hd : 0 < d) :
    ∃ n : ℕ, ∀ l h : ℕ → ℝ, (∀ i, 0 < l i) → Tendsto l atTop (𝓝 0) →
      (∀ i, 0 < h i) → Tendsto h atTop (𝓝 1) → (∀ i, 1/2+(l i)^2 < 1) →
      (∀ i, clock n l h T i ≤ 1) → Nonempty (Stage d l (clock n l h T) p g) := by
  induction s with
  | start =>
    refine ⟨0,?_⟩
    intro l h hl _ _ _ he _
    have heq : clock 0 l h 0 = fun i => 1/2+(l i)^2 := by funext i; simp [clock]
    rw [heq]
    exact ⟨Stage.beginRamp hd hl he⟩
  | @wait T p t g prev ht ih =>
    obtain ⟨n,ih⟩ := ih
    refine ⟨n,?_⟩
    intro l h hl hl' hh hh' he hs
    have hprev (i : ℕ) : clock n l h T i ≤ 1 := by
      have h₁ := hs i
      unfold clock at *
      linarith [mul_pos (hh i) ht]
    obtain ⟨u⟩ := ih l h hl hl' hh hh' he hprev
    let j := fun i => √(h i*t)
    have hj (i) : 0 < j i := sqrt_pos.mpr (mul_pos (hh i) ht)
    have heq : clock n l h (T+t) = advance (clock n l h T) j := by
      funext i
      simp only [clock,advance,j,sq_sqrt (mul_pos (hh i) ht).le]
      ring
    have hlim : Tendsto (fun i => (j i)^2) atTop (𝓝 t) := by
      have he : (fun i => (j i)^2) = fun i => h i*t :=
        funext fun i => sq_sqrt (mul_pos (hh i) ht).le
      rw [he]
      simpa using hh'.mul_const t
    rw [heq] at hs ⊢
    exact ⟨u.wait hj hs ht hlim⟩
  | @move T p g prev q ih =>
    obtain ⟨n,ih⟩ := ih
    refine ⟨n+1,?_⟩
    intro l h hl hl' hh hh' he hs
    have heq : clock (n+1) l h T = fun i => clock n l h T i + l i := by
      funext i
      simp only [clock,Nat.cast_add,Nat.cast_one]
      ring
    rw [heq] at hs ⊢
    obtain ⟨u⟩ := ih l h hl hl' hh hh' he
      (fun i => (le_add_of_nonneg_right (hl i).le).trans (hs i))
    exact ⟨u.move q hd hl hl' hs⟩


/-- Shrink every positive waiting time by a common factor tending to one
to leave room for all changes and the initial ramp. -/
theorem realize (s : Script d (1/2) 0 g) (hd : 0 < d) :
    ∃ l : ℕ → ℝ, (∀ i, 0 < l i) ∧ Tendsto l atTop (𝓝 0) ∧
      Nonempty (Stage d l (fun _ => 1) 0 g) := by
  obtain ⟨n,hs⟩ := s.stages hd
  let F (x : ℝ) := 1 - 2 * (x^2+n*x)
  have hc : Continuous F := by unfold F; fun_prop
  have hf : F 0 = 1 := by simp [F]
  let v (i : ℕ) := 1/((i:ℝ)+1)
  have hv : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfp : Tendsto (fun i => F (v i)) atTop (𝓝 1) :=
    hf ▸ (hc.tendsto 0).comp hv
  have hsmall : Tendsto (fun i => 1/2+(v i)^2) atTop (𝓝 (1/2)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using (hv.pow 2).const_add ((1:ℝ)/2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hfp.eventually_const_lt zero_lt_one).and
    (hsmall.eventually_lt_const (by norm_num : (1:ℝ)/2 < 1)))
  let l := fun i => v (i+N)
  let h := fun i => F (l i)
  have hl (i : ℕ) : 0 < l i := by unfold l v; positivity
  have hlim := hv.comp (tendsto_add_atTop_nat N)
  refine ⟨l,hl,hlim,?_⟩
  have heq : clock n l h (1/2) = fun _ => 1 := by
    funext i
    unfold clock h F
    ring
  rw [← heq]
  exact hs l h hl hlim (fun i => (hN (i+N) (Nat.le_add_left _ _)).1)
    (hfp.comp (tendsto_add_atTop_nat N))
    (fun i => (hN (i+N) (Nat.le_add_left _ _)).2)
    (fun i => by rw [heq])

end Script

/-- Equality of explicit integrals for an ideal program, proved in
`ConeDirections` for the strip law. -/
def Ideal (τ : Measure I) (R : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ D : ℝ in atTop,
    ∃ g : ℝ → ℝ → ℝ, Script (1/D) (1/2) 0 g ∧
      ∀ r : ℝ, |r| ≤ R →
        (∫ z in Ioi (0:ℝ), z * g r z) = max r 0 * mass * strip τ D ρ r (cuts n k)

theorem Ideal.schedules {τ : Measure I} {R : ℝ} (h : Ideal τ R) :
    Schedules τ R := by
  intro n k hk
  filter_upwards [h n k hk] with ρ hρ
  filter_upwards [hρ,eventually_gt_atTop 0] with D hD hD'
  obtain ⟨g,hg,he⟩ := hD
  obtain ⟨l,hl,hlim,⟨s⟩⟩ := hg.realize (by positivity)
  obtain ⟨B,hB⟩ := s.bound
  obtain ⟨U,hU⟩ := s.wall_bound R
  exact ⟨s.pulse,l,B,U,g,s.finish_first hl,hlim,hU,fun i t _ => hB i t,
    s.history _ (fun _ _ _ => rfl),he⟩

theorem Ideal.short {τ : Measure I} {R : ℝ} (h : Ideal τ R) :
    ShortPulses τ R := h.schedules.short


end Transition
end SingleControl.Cone
