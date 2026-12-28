module

public import SingleControl.PulseComparison
public import SingleControl.PulseExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the bounded half-line solution

The competitors need only be continuous on the closed slab and classical
in its interior. The growing exponential dominates their difference at
the artificial outer boundary, uniformly in time.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set Filter Topology Real Heat
open scoped ContDiff

/-- A bounded classical solution with the prescribed initial and wall values.
There is no tail condition on the solution or its derivatives. -/
structure BoundedCell (b : ℝ → ℝ) (r : ℝ) where
  H : ℝ → ℝ → ℝ
  Hz : ℝ → ℝ → ℝ
  cont : ContinuousOn (Function.uncurry H) slab
  bound : ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z → |H t z| ≤ C
  init : ∀ z : ℝ, 0 ≤ z → H 0 z = 0
  wall : ∀ t ∈ Icc (0:ℝ) 1, H t 0 = b t
  space : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (H t) (Hz t z) z
  pde : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → ∃ d : ℝ,
    HasDerivAt (fun s => H s z) d t ∧ HasDerivAt (Hz t) (d - r * b t * Hz t z) z

variable {b : ℝ → ℝ} {r t z : ℝ}

/-- Exponential bounds in particular give a bounded classical solution. -/
def Cell.boundedCell (c : Cell b r) : BoundedCell b r where
  H := c.H
  Hz := c.Hz
  cont := c.cont.continuousOn
  bound := ⟨c.C,fun t ht z hz => (c.decay t ht z hz).1.trans
    (mul_le_of_le_one_right c.nonneg (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))⟩
  init := c.init
  wall := c.wall
  space t ht := c.space t (Ioo_subset_Icc_self ht)
  pde t ht z hz :=
    ⟨_,c.time t ht z hz,c.pde t (Ioo_subset_Icc_self ht) z hz⟩

namespace BoundedCell

variable (c d : BoundedCell b r)

private theorem extend_space (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 < z) :
    HasDerivAt (extend c.H t) (c.Hz t z) z := by
  refine (c.space t ht z hz).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact extend_eq _ (Ioo_subset_Icc_self ht) hy.out.le

private theorem extend_pde (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 < z) :
    ∃ a : ℝ, HasDerivAt (fun s => extend c.H s z) a t ∧
      HasDerivAt (c.Hz t) (a - r * b t * c.Hz t z) z := by
  obtain ⟨a,ha,he⟩ := c.pde t ht z hz
  refine ⟨a,ha.congr_of_eventuallyEq ?_,he⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact extend_eq _ (Ioo_subset_Icc_self hs) hz.le

/-- The growing barrier on the far edge of a finite rectangle. -/
theorem comparison {M ε : ℝ} (hM : 0 ≤ M) (hm : ∀ s ∈ Ioo (0:ℝ) 1, r * b s ≤ M)
    (hε : 0 < ε) (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    c.H t z - d.H t z ≤ ε * exp (z + (1+M)*t) := by
  let v (s y : ℝ) := ε * exp (y + (1+M)*s)
  have hv (s y : ℝ) : HasDerivAt (v s) (v s y) y := by
    simpa only [v,mul_one] using
      (((hasDerivAt_id' y).add_const ((1+M)*s)).exp.const_mul ε)
  have hvt (s y : ℝ) : HasDerivAt (fun w => v w y) ((1+M) * v s y) s := by
    have hd := (((hasDerivAt_id' s).const_mul (1+M)).const_add y).exp.const_mul ε
    unfold v
    convert hd using 1
    ring
  have hv₀ (s y : ℝ) : 0 ≤ v s y := mul_nonneg hε.le (exp_pos _).le
  rw [← extend_eq c.H ht hz,← extend_eq d.H ht hz]
  apply sub_nonpos.mp
  apply maximum_halfline (u := fun s y => extend c.H s y - extend d.H s y - v s y)
    (uz := fun s y => c.Hz s y - d.Hz s y - v s y) _ _ _ _ _ _ ht hz
  · exact ((cont_extend c.cont).sub (cont_extend d.cont)).sub
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_snd.add (continuous_const.mul continuous_fst))))
  · intro y hy
    rw [extend_eq _ ⟨le_rfl,zero_le_one⟩ hy,extend_eq _ ⟨le_rfl,zero_le_one⟩ hy,
      c.init y hy,d.init y hy,sub_self]
    exact sub_nonpos.mpr (hv₀ _ _)
  · intro s hs
    rw [extend_eq _ hs le_rfl,extend_eq _ hs le_rfl,c.wall s hs,d.wall s hs,sub_self]
    exact sub_nonpos.mpr (hv₀ _ _)
  · intro δ hδ
    obtain ⟨C,hC⟩ := c.bound
    obtain ⟨D,hD⟩ := d.bound
    filter_upwards [eventually_ge_atTop (0:ℝ),
      (tendsto_exp_atTop.const_mul_atTop hε).eventually (eventually_ge_atTop (C+D))] with y hy hR
    intro s hs
    rw [extend_eq _ hs hy,extend_eq _ hs hy]
    have hh := (le_abs_self _).trans ((abs_sub (c.H s y) (d.H s y)).trans
      (add_le_add (hC s hs y hy) (hD s hs y hy)))
    have hl : ε * exp y ≤ v s y := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one hM) hs.1))) hε.le
    exact lt_of_le_of_lt (sub_nonpos.mpr (hh.trans (hR.trans hl))) hδ
  · intro s hs y hy
    exact ((c.extend_space hs hy).sub (d.extend_space hs hy)).sub (hv s y)
  · intro s hs y hy he
    obtain ⟨a,ha,haz⟩ := c.extend_pde hs hy
    obtain ⟨k,hk,hkz⟩ := d.extend_pde hs hy
    refine ⟨_,_,(ha.sub hk).sub (hvt s y),(haz.sub hkz).sub (hv s y),?_⟩
    have h := mul_le_mul_of_nonneg_right (hm s hs) (hv₀ s y)
    rw [← sub_eq_zero.mp he, mul_sub] at h
    rw [← sub_eq_zero.mp he]
    linarith only [h]

theorem le (hb : Continuous b) (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    c.H t z ≤ d.H t z := by
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_const.mul hb : Continuous (fun s => r * b s)).continuousOn
  have hM := (norm_nonneg _).trans (hm 0 ⟨le_rfl,zero_le_one⟩)
  have h (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : r * b s ≤ M :=
    (le_abs_self _).trans (hm s (Ioo_subset_Icc_self hs))
  have hlim : Tendsto (fun ε : ℝ => ε * exp (z + (1+M)*t)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul] using h₀.mul_const (exp (z + (1+M)*t))
  apply sub_nonpos.mp
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact c.comparison d hM h hε ht hz

/-- Bounded classical solutions agree everywhere on the closed slab. -/
theorem unique (hb : Continuous b) (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    c.H t z = d.H t z :=
  le_antisymm (c.le d hb ht hz) (d.le c hb ht hz)

end BoundedCell

/-- Existence and uniqueness in the class of bounded classical solutions. -/
theorem Cell.exists_bounded_unique (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 1) (r : ℝ) :
    ∃ c : Cell b r, ∀ d : BoundedCell b r, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      d.H t z = c.H t z := by
  obtain ⟨c⟩ := Cell.exists hb hs r
  exact ⟨c,fun d _ ht _ hz => d.unique c.boundedCell hb.continuous ht hz⟩

end SingleControl.Pulse
