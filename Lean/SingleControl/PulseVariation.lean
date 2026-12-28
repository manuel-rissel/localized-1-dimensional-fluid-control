module

public import SingleControl.PulseTotal
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variation along disjoint pulse intervals

The cumulative variation can charge jumps including at slot endpoints.
The estimate only requires that the open pulse intervals are disjoint.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory

/-- A real-valued upper bound for cumulative variation, allowing jump times. -/
def Controls (T : ℝ) (u g : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |u y - u x| ≤ g y - g x

def Variation (T V : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ g, Controls T u g ∧ g T - g 0 ≤ V

variable {T V B L R : ℝ} {u g ρ : ℝ → ℝ}

theorem variation_of_bv (h : BoundedVariationOn u (Icc 0 T))
    (hv : (eVariationOn u (Icc 0 T)).toReal ≤ V) : Variation T V u := by
  let g t := (eVariationOn u (Icc 0 T ∩ Icc 0 t)).toReal
  have hn : ∀ a b, eVariationOn u (Icc 0 T ∩ Icc a b) ≠ ⊤ :=
    fun _ _ => (lt_of_le_of_lt (eVariationOn.mono _ inter_subset_left) h.lt_top).ne
  refine ⟨g, ?_, ?_⟩
  · intro x y hx hxy hy
    have he := congrArg ENNReal.toReal (eVariationOn.Icc_add_Icc u hx hxy
      (show x ∈ Icc 0 T from ⟨hx,hxy.trans hy⟩))
    rw [ENNReal.toReal_add (hn _ _) (hn _ _)] at he
    have hd := ENNReal.toReal_mono (hn x y) (eVariationOn.edist_le u
      (show y ∈ Icc 0 T ∩ Icc x y from ⟨⟨hx.trans hxy,hy⟩,hxy,le_rfl⟩)
      ⟨⟨hx,hxy.trans hy⟩,le_rfl,hxy⟩)
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg,Real.dist_eq] at hd
    unfold g
    linarith
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (by simpa [g] using hv)

theorem Controls.mono (hv : Controls T u g) : MonotoneOn g (Icc 0 T) := by
  intro x hx y hy hxy
  exact sub_nonneg.mp ((abs_nonneg _).trans (hv x y hx.1 hxy hy.2))

theorem Variation.neg (hv : Variation T V u) : Variation T V (fun t => -u t) := by
  obtain ⟨g,hg,hv⟩ := hv
  refine ⟨g,?_,hv⟩
  intro x y hx hxy hy
  rw [neg_sub_neg,abs_sub_comm]
  exact hg _ _ hx hxy hy

theorem Variation.multiplier (hv : Variation T V u) (hu : ∀ t ∈ Icc 0 T, |u t| ≤ B)
    (hR : 0 ≤ R) (hr : ∀ t ∈ Icc 0 T, |ρ t| ≤ R)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |ρ y - ρ x| ≤ L * (y-x)) :
    Variation T (R * V + L * T * B) (fun t => ρ t * u t) := by
  obtain ⟨g,hg,hv⟩ := hv
  refine ⟨fun t => R * g t + L * t * B,?_,by linarith [mul_le_mul_of_nonneg_left hv hR]⟩
  intro x y hx hxy hy
  rw [show ρ y * u y - ρ x * u x = ρ y * (u y - u x) + (ρ y - ρ x) * u x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hr y ⟨hx.trans hxy,hy⟩) (hg x y hx hxy hy)
    (abs_nonneg _) hR) (mul_le_mul (hl x y hx hxy hy) (hu x ⟨hx,hxy.trans hy⟩)
    (abs_nonneg _) ((abs_nonneg _).trans (hl x y hx hxy hy)))).trans ?_
  exact le_of_eq (by ring)

variable {ι : Type*} {p : ι → Slot} {Δ : ℝ}

theorem slot_in_time (hp : Packed T Δ p) (i : ι) :
    Flux.times (p i).stop (p i).r ⊆ Icc 0 T := by
  have h : (p i).stop - (p i).r ^ 2 < (p i).stop :=
    sub_lt_self _ (pow_pos (p i).pos _)
  exact Icc_subset_Icc (hp.afterZero i) ((Ioo_subset_Ioo_iff h).mp (hp.inside i)).2

theorem slot_order (hp : Packed T Δ p) {i j : ι}
    (hne : i ≠ j) (hle : (p i).stop ≤ (p j).stop) :
    (p i).stop ≤ (p j).stop - (p j).r ^ 2 := by
  by_contra! hk
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (sub_lt_self (p i).stop
    (pow_pos (p i).pos 2)) hk)
  exact Set.disjoint_left.mp (hp.separated hne)
    (show t ∈ (p i).window from ⟨(max_lt_iff.mp ht).1,ht'⟩)
    ⟨(max_lt_iff.mp ht).2,ht'.trans_le hle⟩

theorem slot_variation [Fintype ι] (hp : Packed T Δ p) (hm : MonotoneOn g (Icc 0 T)) (ht : 0 ≤ T) :
    ∑ i, (g (p i).stop - g ((p i).stop - (p i).r ^ 2)) ≤ g T - g 0 := by
  classical
  suffices ∀ (J : Finset ι) (t : ℝ), 0 ≤ t → t ≤ T → (∀ i ∈ J, (p i).stop ≤ t) →
      ∑ i ∈ J, (g (p i).stop - g ((p i).stop - (p i).r ^ 2)) ≤ g t - g 0 by
    exact this Finset.univ T ht le_rfl (fun i _ => (slot_in_time hp i
      (show (p i).stop ∈ Flux.times (p i).stop (p i).r from
      ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩)).2)
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro t h₀ ht' he
    by_cases hJ : J.Nonempty
    · obtain ⟨i,hi,hmax⟩ := J.exists_max_image (fun j => (p j).stop) hJ
      have hle := (sub_le_self (p i).stop (sq_nonneg (p i).r)).trans (he i hi)
      have hh := ih (J.erase i) (Finset.erase_ssubset hi) _ (hp.afterZero i)
        (hle.trans ht') (fun j hj => slot_order hp (Finset.mem_erase.mp hj).1
          (hmax j (Finset.mem_erase.mp hj).2))
      have hm' := hm (slot_in_time hp i (show (p i).stop ∈ Flux.times (p i).stop (p i).r from
        ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩)) ⟨h₀,ht'⟩ (he i hi)
      rw [← Finset.add_sum_erase _ _ hi]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ,Finset.sum_empty]
      exact sub_nonneg.mpr (hm (left_mem_Icc.mpr ht) ⟨h₀,ht'⟩ h₀)

end SingleControl.Pulse.Cartesian
