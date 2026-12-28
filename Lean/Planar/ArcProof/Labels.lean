module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Smooth labels for two intervals of different lengths

Join two positive-slope parametrizations inside a short interval where
the second one is strictly higher. The monotone transition introduces
a nonnegative term in the derivative. Four such joins give affine
arclength on both prescribed intervals, with arbitrarily short margins.
-/

@[expose] public noncomputable section
namespace Planar.ArcControl.Labels
open Set Filter
open scoped ContDiff Topology

structure Rising (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  pos : ∀ y, 0 < deriv f y

private theorem join {f g : ℝ → ℝ} (hf : Rising f) (hg : Rising g)
    {a b : ℝ} (hab : a < b) (hfg : f a < g a ∨ f b < g b) :
    ∃ h : ℝ → ℝ, Rising h ∧ (∀ t ≤ a, h t = f t) ∧ (∀ t ≥ b, h t = g t) := by
  have hint : ∃ r s : ℝ, a ≤ r ∧ r < s ∧ s ≤ b ∧ ∀ t ∈ Icc r s, f t < g t := by
    have ho := isOpen_lt hf.smooth.continuous hg.smooth.continuous
    rcases hfg with ha|hb
    · obtain ⟨u,hu,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
        (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha))
      exact ⟨a,min b u,le_rfl,lt_min hab hu,min_le_left _ _,
        fun _ ht => hs ⟨ht.1,ht.2.trans (min_le_right _ _)⟩⟩
    · obtain ⟨u,hu,hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
        (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb))
      exact ⟨max a u,b,le_max_left _ _,max_lt hab hu,le_rfl,
        fun _ ht => hs ⟨(le_max_right _ _).trans ht.1,ht.2⟩⟩
  obtain ⟨r,s,hr,hrs,hs,hlt⟩ := hint
  have hd := sub_pos.mpr hrs
  let θ := fun t => Real.smoothTransition ((t-r)/(s-r))
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hm : Monotone θ := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hd.le)
  let h : ℝ → ℝ := fun t => f t + θ t * (g t - f t)
  have hl (t : ℝ) (ht : t ≤ r) : h t = f t := by
    simp [h,θ,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)]
  have hu (t : ℝ) (ht : s ≤ t) : h t = g t := by
    simp [h,θ,Real.smoothTransition.one_of_one_le
      ((one_le_div hd).mpr (sub_le_sub_right ht r))]
  refine ⟨h,⟨hf.smooth.add (hθ.mul (hg.smooth.sub hf.smooth)),?_⟩,
    fun t ht => hl t (ht.trans hr),fun t ht => hu t (hs.trans ht)⟩
  intro t
  by_cases htr : t < r
  · have he : h =ᶠ[𝓝 t] f := (gt_mem_nhds htr).mono fun z hz => hl z (le_of_lt hz)
    rw [he.deriv_eq]
    exact hf.pos _
  by_cases hts : s < t
  · have he : h =ᶠ[𝓝 t] g := (lt_mem_nhds hts).mono fun z hz => hu z (le_of_lt hz)
    rw [he.deriv_eq]
    exact hg.pos _
  have hft := (hf.smooth.differentiable (by simp) t).hasDerivAt
  have hgt := (hg.smooth.differentiable (by simp) t).hasDerivAt
  have htt := (hθ.differentiable (by simp) t).hasDerivAt
  have hp : 0 ≤ deriv θ t * (g t - f t) :=
    mul_nonneg hm.deriv_nonneg (sub_nonneg.mpr (hlt t ⟨le_of_not_gt htr,le_of_not_gt hts⟩).le)
  have h₀ : 0 ≤ θ t := Real.smoothTransition.nonneg _
  have h₁ : θ t ≤ 1 := Real.smoothTransition.le_one _
  have hc : 0 < (1-θ t) * deriv f t + θ t * deriv g t := by
    rcases h₀.eq_or_lt with hzero|hpos
    · simpa [← hzero] using hf.pos t
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) (hf.pos t).le)
      (mul_pos hpos (hg.pos t))
  rw [show deriv h t = _ from (hft.add (htt.mul (hgt.sub hft))).deriv, Pi.sub_apply]
  linarith

private theorem line {m : ℝ} (hm : 0 < m) (a b : ℝ) :
    Rising (fun t => b + m*(t-a)) := by
  refine ⟨contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)),?_⟩
  intro t
  rw [((((hasDerivAt_id' t).sub_const a).const_mul m).const_add b).deriv,mul_one]
  exact hm

/-- Inlet labels carry the affine arclength coordinate L(y−1).
The outlet starts at s and has its own length M. -/
theorem parametrization {L M s δ : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hs : L < s) (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, Rising h ∧ -δ < h 0 ∧ h 5 < s+M+δ ∧
      (∀ t ∈ Icc (1:ℝ) 2, h t = L*(t-1)) ∧
      (∀ t ∈ Icc (3:ℝ) 4, h t = s+M*(t-3)) := by
  let ε := min δ (s-L) / 3
  have he : 0 < ε := div_pos (lt_min hδ (sub_pos.mpr hs)) (by norm_num)
  have he₁ : 2*ε < δ := by unfold ε; linarith [min_le_left δ (s-L)]
  have he₂ : L+2*ε < s := by unfold ε; linarith [min_le_right δ (s-L)]
  obtain ⟨f,hf,hf₀,hf₁⟩ := join (line he 1 (-ε)) (line hL 1 0)
    (a := 0) (b := 1) (by norm_num) (Or.inr (by simp; exact he))
  obtain ⟨g,hg,hg₀,hg₁⟩ := join hf (line he 1 L)
    (a := 2) (b := 5/2) (by norm_num) (Or.inl (by rw [hf₁ 2 (by norm_num)]; linarith))
  obtain ⟨q,hq,hq₀,hq₁⟩ := join hg (line hM 3 s)
    (a := 5/2) (b := 3) (by norm_num) (Or.inr (by rw [hg₁ 3 (by norm_num)]; linarith))
  obtain ⟨h,hh,hh₀,hh₁⟩ := join hq (line he 3 (s+M))
    (a := 4) (b := 5) (by norm_num) (Or.inl (by rw [hq₁ 4 (by norm_num)]; linarith))
  refine ⟨h,hh,?_,?_,?_,?_⟩
  · rw [hh₀ 0 (by norm_num),hq₀ 0 (by norm_num),hg₀ 0 (by norm_num),hf₀ 0 le_rfl]
    linarith
  · rw [hh₁ 5 le_rfl]
    linarith
  · intro t ht
    rw [hh₀ t (by linarith [ht.2]), hq₀ t (by linarith [ht.2]),hg₀ t ht.2,hf₁ t ht.1,zero_add]
  · intro t ht
    rw [hh₀ t ht.2,hq₁ t ht.1]

end Planar.ArcControl.Labels
