module

public import SingleControl.PulseWallDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Depth versus distance to the wall

We use the Euclidean length in Cartesian coordinates. A compact
interior set is separated from the frontier. In the open collar a
maximum argument transfers such a bound at depth δ to smaller depths.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ c : ℝ} {A E : Set Plane} {f : Frame L}

def separation (x y : Plane) : ℝ := √((x.1-y.1)^2+(x.2-y.2)^2)
def axisDist (x y : Plane) : ℝ := |x.1-y.1| + |x.2-y.2|

lemma separation_le (x y : Plane) : separation x y ≤ axisDist x y := by
  unfold separation axisDist
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith [sq_abs (x.1-y.1),sq_abs (x.2-y.2),
    mul_nonneg (abs_nonneg (x.1-y.1)) (abs_nonneg (x.2-y.2))]

lemma separation_pos {x y : Plane} (h : x ≠ y) : 0 < separation x y := by
  unfold separation
  apply sqrt_pos_of_pos
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun hh => h (Prod.ext he hh)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)

lemma deriv_separation {g : ℝ → Plane} {w y : Plane} {t : ℝ}
    (hg : HasDerivAt g w t) (hne : g t ≠ y) :
    HasDerivAt (fun z => separation (g z) y) (dot (g t-y) w / separation (g t) y) t := by
  have h₁ : HasDerivAt (fun z => (g z).1) w.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
  have h₂ : HasDerivAt (fun z => (g z).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
  have hn := (sqrt_pos.mp (separation_pos hne)).ne'
  have hh := (((h₁.sub_const y.1).pow 2).add ((h₂.sub_const y.2).pow 2)).sqrt hn
  refine hh.congr_deriv ?_
  simp [separation,dot]
  ring

lemma distances_from_frontier {D : Set Plane} (ha : IsCompact A)
    (hd : IsCompact D) (hs : D ⊆ interior A) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ D, ∀ y ∈ frontier A, η ≤ separation x y := by
  have hf : IsCompact (frontier A) := ha.of_isClosed_subset isClosed_frontier
    (by rw [ha.isClosed.frontier_eq]; exact sdiff_subset)
  by_cases he : (D ×ˢ frontier A).Nonempty
  · have hc : Continuous (Function.uncurry separation) := by
      unfold Function.uncurry separation
      fun_prop
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hd.prod hf).exists_isMinOn he hc.continuousOn
    have hn : x ≠ y := by rintro rfl; exact hy.2 (hs hx)
    exact ⟨_,separation_pos hn,fun a ha b hb => hm (a := (a,b)) ⟨ha,hb⟩⟩
  · exact ⟨1,one_pos,fun a ha b hb => (he ⟨(a,b),ha,hb⟩).elim⟩

private lemma dot_decomposition (f : Frame L) (s : ℝ) (x y : Plane) :
    dot (x-y) (f.T s)^2 + dot (x-y) (-f.n s)^2 = separation x y ^ 2 := by
  unfold separation
  rw [sq_sqrt (by positivity)]
  simp only [dot,Frame.T,rotate,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
  linear_combination ((x.1-y.1)^2+(x.2-y.2)^2) * f.unit s

private lemma no_inner_max (hc : 1 < c) {y : Plane} {s d : ℝ} (hj : 0 < f.J s d)
    (hn : f.chart s d ≠ y)
    (ht : IsLocalMax (fun r => d-c*separation (f.chart r d) y) s)
    (hz : IsLocalMax (fun z => z-c*separation (f.chart s z) y) d) : False := by
  have ha := ht.hasDerivAt_eq_zero
    (((deriv_separation (g := fun r => f.chart r d) (f.ds s d) hn).const_mul c).const_sub d)
  have hb := hz.hasDerivAt_eq_zero
    ((hasDerivAt_id' d).sub ((deriv_separation (f.dd s d) hn).const_mul c))
  have hp := separation_pos hn
  have hcp : 0 < c := by linarith
  have hs : dot (f.chart s d-y) (f.J s d • f.T s) =
      f.J s d * dot (f.chart s d-y) (f.T s) := by simp [dot]; ring
  rw [hs] at ha
  have h₁ : dot (f.chart s d-y) (f.T s) = 0 := by
    field_simp at ha
    simpa [hcp.ne',hj.ne'] using ha
  have h₂ : c*dot (f.chart s d-y) (-f.n s) = separation (f.chart s d) y := by
    field_simp at hb
    linarith
  have hh := dot_decomposition f s (f.chart s d) y
  rw [h₁,zero_pow (by decide),zero_add] at hh
  have hh' := congrArg (fun a : ℝ => a^2) h₂
  rw [mul_pow,hh] at hh'
  nlinarith [mul_pos (show 0 < c^2-1 by nlinarith) (sq_pos_of_pos hp)]

namespace Tube
variable (T : Tube f A E δ)
include T

private lemma depth_aux (hc : 1 < c) {y : Plane} (hy : y ∈ frontier A)
    (hh : ∀ s ∈ Icc 0 L, δ ≤ c * separation (f.chart s δ) y)
    {x z : ℝ} (hx : x ∈ Icc 0 L) (hz : z ∈ Ioo 0 δ) :
    z ≤ c * separation (f.chart x z) y := by
  let F := fun p : Plane => p.2-c*separation (f.map p) y
  have hF : Continuous F := by unfold F separation; fun_prop
  have hz' : (x,z) ∈ Icc 0 L ×ˢ Icc 0 δ := ⟨hx,Ioo_subset_Icc_self hz⟩
  obtain ⟨⟨s,d⟩,⟨hs,hd⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(x,z),hz'⟩ hF.continuousOn
  change d ∈ Icc (0 : ℝ) δ at hd
  by_contra! h
  have hp : 0 < d-c*separation (f.chart s d) y := (sub_pos.mpr h).trans_le (hm hz')
  have hcp : 0 < c := by linarith
  have hd₀ : 0 < d := by
    have hnn : 0 ≤ c*separation (f.chart s d) y := by unfold separation; positivity
    linarith
  have hd₁ : d < δ := by
    refine lt_of_le_of_ne hd.2 ?_
    rintro rfl
    exact (hh _ hs).not_gt (sub_pos.mp hp)
  have hdi : d ∈ Ioc 0 (2*δ) := ⟨hd₀,by linarith⟩
  have hn : f.chart s d ≠ y := fun he => hy.2 (he ▸ T.inner s d hdi)
  refine no_inner_max hc (T.regular s d (Ioc_subset_Icc_self hdi)) hn ?_ ?_
  · refine Eventually.of_forall fun r => ?_
    have hp : Function.Periodic (fun q => f.chart q d) L := fun q => f.add_period q d
    have hq := hp.zsmul (toIcoDiv f.length 0 r) (toIcoMod f.length 0 r)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hq
    change d-c*separation (f.chart r d) y ≤ _
    rw [hq]
    exact hm (a := (toIcoMod f.length 0 r,d))
      ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length r),hd⟩
  · filter_upwards [Icc_mem_nhds hd₀ hd₁] with r hr
    exact hm (a := (s,r)) ⟨hs,hr⟩

theorem depth_le :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ frontier A, ∀ s ∈ Icc 0 L, ∀ d ∈ Ioo 0 δ,
      d ≤ c * axisDist (f.chart s d) y := by
  let g := fun s => f.chart s δ
  have hg : Continuous g := by unfold g Frame.chart; fun_prop
  have hsub : g '' (Icc 0 L) ⊆ interior A := by
    rintro _ ⟨s,_,rfl⟩
    exact T.inner s δ ⟨T.depth,by linarith [T.depth]⟩
  obtain ⟨η,hη,he⟩ := distances_from_frontier T.compact (isCompact_Icc.image hg) hsub
  let c := 2 + δ/η
  have hd := T.depth
  have hc : 1 < c := by unfold c; linarith [div_pos hd hη]
  have hcp : 0 < c := by linarith
  refine ⟨c,hcp,fun y hy s hs d h => ?_⟩
  have hout (s : ℝ) (hs : s ∈ Icc 0 L) : δ ≤ c * separation (f.chart s δ) y :=
    (show δ ≤ c * η by unfold c; rw [add_mul,div_mul_cancel₀ _ hη.ne']; linarith).trans
      (mul_le_mul_of_nonneg_left (he _ ⟨s,hs,rfl⟩ _ hy) hcp.le)
  exact (T.depth_aux hc hy hout hs h).trans
    (mul_le_mul_of_nonneg_left (separation_le _ _) hcp.le)

end Tube
end SingleControl.Pulse.Cartesian
