module

public import SingleControl.PulseParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform gradient estimate for a bounded range of drift parameters

A wall barrier gives a Lipschitz bound in the normal distance at the wall.
The equation for a translated difference has no source. Applying the
decaying half-line barrier to that equation proves the same bound with
exponential decay at every depth, without differentiating the PDE.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

/-- Comparison with L exp(t) (1 - exp(-k z)), where k = D + 1.
The limiting inequality at large z is obtained from the decay of u. -/
theorem near_wall {u uz : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {D L C : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (ha : ∀ t ∈ Ioo (0:ℝ) 1, |a t| ≤ D)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ L) (hb' : ∀ t ∈ Icc (0:ℝ) 1, |deriv b t| ≤ L)
    (hsm : Differentiable ℝ b)
    (hc : Continuous (Function.uncurry u))
    (hi : ∀ z : ℝ, 0 ≤ z → u 0 z = 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, u t 0 = b t)
    (htail : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z → u t z ≤ C * exp (-z))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (u t) (uz t z) z)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z →
      ∃ d : ℝ, HasDerivAt (fun s => u s z) d t ∧ HasDerivAt (uz t) (d - a t * uz t z) z)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    u t z - b t ≤ L * exp t * (1-exp (-((D+1)*z))) := by
  let k := D+1
  have hk : 1 ≤ k := by unfold k; linarith
  have hkg : 0 < k := zero_lt_one.trans_le hk
  let V (s y : ℝ) := L * exp s * (1 - exp (-(k*y)))
  let G (s y : ℝ) := L * exp s * k * exp (-(k*y))
  have hv (s y : ℝ) : HasDerivAt (V s) (G s y) y := by
    have h := (((((hasDerivAt_id' y).const_mul k).neg.exp).const_sub 1).const_mul (L*exp s))
    unfold V G
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hg (s y : ℝ) : HasDerivAt (G s) (-k*G s y) y := by
    have h := ((((hasDerivAt_id' y).const_mul k).neg.exp).const_mul (L*exp s*k))
    unfold G
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hv' (s y : ℝ) : HasDerivAt (fun τ => V τ y) (V s y) s :=
    ((hasDerivAt_exp s).const_mul L).mul_const _
  have he (s : ℝ) (hs : 0 ≤ s) : L ≤ L*exp s :=
    le_mul_of_one_le_right hL (one_le_exp_iff.mpr hs)
  have h₀ : b 0 = 0 := (hw 0 ⟨le_rfl,zero_le_one⟩).symm.trans (hi 0 le_rfl)
  apply sub_nonpos.mp
  apply maximum_halfline (u := fun s y => u s y - b s - V s y)
    (uz := fun s y => uz s y - G s y) _ _ _ _ _ _ ht hz
  · exact (hc.sub (hsm.continuous.comp continuous_fst)).sub
      ((continuous_const.mul (continuous_exp.comp continuous_fst)).mul
        (continuous_const.sub (continuous_exp.comp (continuous_const.mul continuous_snd).neg)))
  · intro y hy
    rw [hi _ hy,h₀,sub_zero,zero_sub,neg_nonpos]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hkg.le hy))))
  · intro s hs
    simp [hw s hs,V]
  · intro ε hε
    have h : Tendsto (fun y : ℝ => (C+L) * exp (-y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (C+L)
    filter_upwards [eventually_ge_atTop (0:ℝ),h.eventually (gt_mem_nhds hε)] with y hy hy'
    intro s hs
    have he' : exp (-(k*y)) ≤ exp (-y) :=
      exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hy hk))
    have hy₁ : L * (1 - exp (-(k*y))) ≤ V s y :=
      mul_le_mul_of_nonneg_right (he s hs.1) (sub_nonneg.mpr
        (he'.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hy))))
    apply lt_of_le_of_lt _ hy'
    linarith [htail s hs y hy, (neg_le_abs _).trans (hb s hs),
      mul_le_mul_of_nonneg_left he' hL]
  · exact fun s hs y hy => ((hd s hs y hy).sub_const (b s)).sub (hv s y)
  · intro s hs y hy hm
    obtain ⟨d,htime,hspace⟩ := hp s hs y hy
    refine ⟨_,_,(htime.sub (hsm s).hasDerivAt).sub (hv' s y),hspace.sub (hg s y),?_⟩
    have hG : 0 ≤ G s y := by unfold G; positivity
    have hka : 1 ≤ k - a s := by unfold k; linarith [(le_abs_self _).trans (ha s hs)]
    have hG' := mul_le_mul_of_nonneg_right hka hG
    have h₁ : L * exp s * exp (-(k*y)) ≤ G s y :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hk) (exp_pos _).le
    have h₂ : L ≤ V s y + G s y := by unfold V; linarith [he s hs.1.le]
    rw [sub_eq_zero.mp hm]
    linarith [(neg_le_abs _).trans (hb' s (Ioo_subset_Icc_self hs))]

namespace Cell
variable {b : ℝ → ℝ} {r D L : ℝ} (c : Cell b r)

theorem wall_lipschitz (hD : 0 ≤ D) (hL : 0 ≤ L)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, |r*b t| ≤ D)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ L) (hb' : ∀ t ∈ Icc (0:ℝ) 1, |deriv b t| ≤ L)
    (hsm : Differentiable ℝ b)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.H t z - b t| ≤ L * exp 1 * (D+1) * z := by
  have hle : L * exp t * (1-exp (-((D+1)*z))) ≤ L * exp 1 * (D+1) * z := by
    rw [mul_assoc (L*exp 1)]
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht.2) hL)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) |>.trans
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-((D+1)*z))]) (by positivity)
  apply le_trans _ hle
  rw [abs_le]
  constructor
  · apply neg_le.mp
    rw [neg_sub,← neg_sub_neg]
    apply near_wall (u := fun s y => -c.H s y) (uz := fun s y => -c.Hz s y)
      (b := -b) (C := c.C) hD hL ha _ _ hsm.neg c.cont.neg _ _ _
      (fun s hs y hy => (c.space s (Ioo_subset_Icc_self hs) y hy).neg) _ ht hz
    · intro s hs
      simpa only [Pi.neg_apply,abs_neg] using hb s hs
    · intro s hs
      rw [(hsm s).hasDerivAt.neg.deriv,abs_neg]
      exact hb' s hs
    · intro y hy
      simp [c.init y hy]
    · intro s hs
      simp [c.wall s hs]
    · exact fun s hs y hy => (neg_le_abs _).trans (c.decay s hs y hy).1
    · intro s hs y hy
      refine ⟨_,(c.time s hs y hy).neg,?_⟩
      convert (c.pde s (Ioo_subset_Icc_self hs) y hy).neg using 1
      ring
  · exact near_wall hD hL ha hb hb' hsm c.cont c.init c.wall
      (fun s hs y hy => (le_abs_self _).trans (c.decay s hs y hy).1)
      (fun s hs => c.space s (Ioo_subset_Icc_self hs))
      (fun s hs y hy => ⟨_,c.time s hs y hy,c.pde s (Ioo_subset_Icc_self hs) y hy⟩)
      ht hz

theorem translate_bound (hD : 0 ≤ D) (hL : 0 ≤ L)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, |r*b t| ≤ D)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ L) (hb' : ∀ t ∈ Icc (0:ℝ) 1, |deriv b t| ≤ L)
    (hsm : Differentiable ℝ b) {t z δ : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    |c.H t (z+δ) - c.H t z| ≤ L * exp 1 * (D+1) * δ * exp (D+2) * exp (-z) := by
  apply abs_barrier (u := fun s y => c.H s (y+δ)-c.H s y)
    (uz := fun s y => c.Hz s (y+δ)-c.Hz s y) (C := c.C+c.C)
    hD (show 0 ≤ L * exp 1 * (D+1) * δ by positivity) ha _ _ _ _ _ _ ht hz
  · exact (c.cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub c.cont
  · intro y hy
    simp [c.init y hy,c.init _ (add_nonneg hy hδ)]
  · intro s hs
    rw [zero_add,c.wall s hs]
    exact c.wall_lipschitz hD hL ha hb hb' hsm hs hδ
  · intro s hs y hy
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add
      ((c.decay s hs _ (add_nonneg hy hδ)).1.trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith)) c.nonneg)) (c.decay s hs y hy).1)
  · intro s hs y hy
    have hs' := Ioo_subset_Icc_self hs
    simpa using! ((c.space s hs' _ (add_pos_of_pos_of_nonneg hy hδ)).comp y
      ((hasDerivAt_id' y).add_const δ)).sub (c.space s hs' y hy)
  · intro s hs y hy
    have hs' := Ioo_subset_Icc_self hs
    have h₁ := add_pos_of_pos_of_nonneg hy hδ
    have hd := ((c.pde s hs' _ h₁).comp y ((hasDerivAt_id' y).add_const δ)).sub (c.pde s hs' y hy)
    refine ⟨_,_,(c.time s hs _ h₁).sub (c.time s hs y hy),hd,?_⟩
    have hz' : 0 ≤ L * exp 1 * (D+1) * δ * exp (-y) := by positivity
    convert (abs_nonneg (0:ℝ)).trans ((abs_zero).le.trans hz') using 1
    rw [show c.Ht s (y+δ) - c.Ht s y -
        ((c.Ht s (y+δ) - r * b s * c.Hz s (y+δ)) * 1 - (c.Ht s y - r*b s*c.Hz s y)) -
        r*b s*(c.Hz s (y+δ)-c.Hz s y) = 0 by ring,abs_zero]

/-- The spatial derivative has a uniform bound on every bounded
parameter interval. Neither the constant C of a particular solution
nor any third derivative enters the result. -/
theorem gradient_decay (hD : 0 ≤ D) (hL : 0 ≤ L)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, |r*b t| ≤ D)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ L) (hb' : ∀ t ∈ Icc (0:ℝ) 1, |deriv b t| ≤ L)
    (hsm : Differentiable ℝ b) {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.Hz t z| ≤ L * exp 1 * (D+1) * exp (D+2) * exp (-z) := by
  have hj : ∀ x : ℝ, 0 < x →
      |c.Hz t x| ≤ L * exp 1 * (D+1) * exp (D+2) * exp (-x) := by
    intro x hx
    apply le_of_tendsto (c.space t ht x hx).tendsto_slope_zero_right.abs
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hp : 0 < δ := hδ
    rw [smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
    apply le_trans (mul_le_mul_of_nonneg_left (c.translate_bound hD hL ha hb hb' hsm ht hx.le hp.le)
      (inv_nonneg.mpr hp.le))
    field_simp
    exact le_rfl
  have hg : Continuous (fun x => |c.Hz t x|) :=
    (c.contZ.comp (continuous_const.prodMk continuous_id)).abs
  have he : Continuous (fun x : ℝ => L * exp 1 * (D+1) * exp (D+2) * exp (-x)) :=
    continuous_const.mul (continuous_exp.comp continuous_id.neg)
  apply le_of_tendsto_of_tendsto
    (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z)))
    (he.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z)))
  filter_upwards [self_mem_nhdsWithin] with x hx using hj x (hz.trans_lt hx.out)

/-- The same exponential constant works for the value and spatial
derivative, on the entire parameter interval. Only compact smoothness of
the boundary signal is used, without a zero-integral hypothesis. -/
theorem bounded_parameters (hsm : ContDiff ℝ (⊤ : ℕ∞) b) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, |r| ≤ R → ∀ c : Cell b r,
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      |c.H t z| ≤ K * exp (-z) ∧ |c.Hz t z| ≤ K * exp (-z) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hsm.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hsm.continuous_deriv (by simp)).continuousOn
  let L := max A B
  have hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ L := fun t ht => (hA t ht).trans (le_max_left _ _)
  have hb' : ∀ t ∈ Icc (0:ℝ) 1, |deriv b t| ≤ L :=
    fun t ht => (hB t ht).trans (le_max_right _ _)
  have hL := (abs_nonneg (b 0)).trans (hb 0 ⟨le_rfl,zero_le_one⟩)
  let K₀ := L * exp (R*L+2)
  let K₁ := L * exp 1 * (R*L+1) * exp (R*L+2)
  refine ⟨max K₀ K₁,le_max_of_le_left (mul_nonneg hL (exp_pos _).le),?_⟩
  intro r hr c t ht z hz
  have ha : ∀ s ∈ Ioo (0:ℝ) 1, |r*b s| ≤ R*L := by
    intro s hs
    rw [abs_mul]
    exact mul_le_mul hr (hb s (Ioo_subset_Icc_self hs)) (abs_nonneg _) hR
  exact ⟨(c.uniform_decay hL hb hr ht hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left K₀ K₁) (exp_pos _).le),
    (c.gradient_decay (mul_nonneg hR hL) hL ha hb hb' (hsm.differentiable (by simp)) ht hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right K₀ K₁) (exp_pos _).le)⟩

end Cell
end SingleControl.Pulse
