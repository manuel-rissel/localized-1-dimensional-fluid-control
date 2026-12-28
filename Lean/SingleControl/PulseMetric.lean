module

public import SingleControl.PulseDominated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuous distance majorant for transported packets

We cap the distance to the frontier at the collar width. This distance
is Lipschitz in the product metric, and is comparable to depth in the
collar with a uniform lower bound on the compact core.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {L δ ρ K : ℝ} {A E : Set Plane} {f : Frame L} {p : Plane → ℝ}

def wallDist (A : Set Plane) (δ : ℝ) (x : Plane) :=
  min δ (Metric.infDist x (frontier A))

theorem wallDist_continuous (A : Set Plane) (δ : ℝ) : Continuous (wallDist A δ) :=
  continuous_const.inf (Metric.continuous_infDist_pt _)

theorem wallDist_shift (A : Set Plane) (δ : ℝ) (x y : Plane) :
    wallDist A δ x ≤ wallDist A δ y + dist x y := by
  unfold wallDist
  rw [← min_add_add_right]
  exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg))
    ((min_le_right _ _).trans Metric.infDist_le_infDist_add_dist)

theorem Frame.unit_norm {L : ℝ} (f : Frame L) (s : ℝ) : ‖f.n s‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  refine max_le ?_ ?_
  · nlinarith [sq_abs (f.n s).1,sq_nonneg (f.n s).2,f.unit s]
  · nlinarith [sq_abs (f.n s).2,sq_nonneg (f.n s).1,f.unit s]

lemma axisDist_le (x y : Plane) : axisDist x y ≤ 2*dist x y := by
  unfold axisDist
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

namespace Tube
variable (T : Tube f A E δ)
include T

theorem wallDist_upper (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    wallDist A δ (f.chart s d) ≤ d := by
  have hw : f.point s ∈ frontier A := by rw [T.wall]; exact mem_range_self _
  refine (min_le_right _ _).trans ((Metric.infDist_le_dist_of_mem hw).trans ?_)
  rw [dist_eq_norm,Frame.chart,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd (f.unit_norm s)

theorem wallDist_lower :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ s, ∀ d ∈ Icc 0 δ, d ≤ B * wallDist A δ (f.chart s d)) ∧
      (∀ x ∈ E, δ ≤ B * wallDist A δ x) := by
  let g := fun s => f.chart s δ
  have hg : Continuous g := by unfold g Frame.chart; fun_prop
  have hs : E ∪ (g '' Icc 0 L) ⊆ interior A := by
    refine union_subset (by rw [T.part]; exact subset_union_right) ?_
    rintro _ ⟨s,_,rfl⟩
    exact T.inner s δ ⟨T.depth,by linarith [T.depth]⟩
  obtain ⟨η,hη,he⟩ := distances_from_frontier T.compact
    (T.core.union (isCompact_Icc.image hg)) hs
  obtain ⟨c,hc,hdepth⟩ := T.depth_le
  let B := max 1 (max (2*c) (2*δ/η))
  have hB : 1 ≤ B := le_max_left _ _
  have h₁ : 2*c ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 2*δ/η ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hpos : 0 < B := zero_lt_one.trans_le hB
  have hn : (frontier A).Nonempty := by rw [T.wall]; exact range_nonempty _
  have hd := T.depth
  have aux (x : Plane) (d : ℝ) (hd' : d ≤ δ)
      (h : ∀ y ∈ frontier A, d ≤ B * dist x y) : d ≤ B * wallDist A δ x := by
    rw [mul_comm,← div_le_iff₀ hpos,wallDist]
    refine le_min ((div_le_iff₀ hpos).mpr
      (hd'.trans (le_mul_of_one_le_right hd.le hB))) ((Metric.le_infDist hn).mpr ?_)
    intro y hy
    rw [div_le_iff₀ hpos,mul_comm]
    exact h _ hy
  have hsep (x : Plane) (hx : x ∈ E ∪ (g '' Icc 0 L)) : δ ≤ B * wallDist A δ x := by
    apply aux x δ le_rfl
    intro y hy
    have h := (he x hx y hy).trans ((separation_le _ _).trans (axisDist_le _ _))
    nlinarith [mul_le_mul_of_nonneg_left h hpos.le,(div_le_iff₀ hη).mp h₂]
  refine ⟨B,hB,?_,fun x hx => hsep _ (Or.inl hx)⟩
  intro s d h
  have hp : Function.Periodic (fun q => f.chart q d) L := fun q => f.add_period q d
  have hq := hp.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at hq
  rw [hq]
  have hh := Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length s)
  rcases h.2.eq_or_lt with heq|hl
  · rw [heq]
    exact hsep _ (Or.inr ⟨_,hh,rfl⟩)
  apply aux _ d h.2
  intro y hy
  rcases h.1.eq_or_lt with heq|hl'
  · rw [← heq]; exact mul_nonneg hpos.le dist_nonneg
  refine (hdepth y hy _ hh d ⟨hl',hl⟩).trans
    ((mul_le_mul_of_nonneg_left (axisDist_le _ _) hc.le).trans ?_)
  rw [← mul_assoc,mul_comm c]
  exact mul_le_mul_of_nonneg_right h₁ dist_nonneg

end Tube

theorem Envelope.wall_bound (hp : Envelope f A E δ ρ K p) (T : Tube f A E δ)
    {x : Plane} (hx : x ∈ interior A) :
    |p x| ≤ K*exp (-(wallDist A δ x / ρ))/ρ := by
  have h (d : ℝ) (hd : wallDist A δ x ≤ d) :
      K*exp (-(d/ρ))/ρ ≤ K*exp (-(wallDist A δ x / ρ))/ρ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hd hp.pos.le))) hp.nn) hp.pos.le
  rw [T.part] at hx
  rcases hx with ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩ | hh
  · exact (hp.collar s d (Ioo_subset_Icc_self hd)).trans (h d (T.wallDist_upper s hd.1.le))
  · exact (hp.core x hh).trans (h δ (min_le_left _ _))

end SingleControl.Pulse.Cartesian
