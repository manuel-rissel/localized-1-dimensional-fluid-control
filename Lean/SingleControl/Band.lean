module
public import SingleControl.Packets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # A band carrying all inverse branches of a positive regular level

Local inverse charts give one branch at every preimage. Compactness of the
complement of their sources excludes new branches entering the band.
-/
@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set MeasureTheory Filter Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c) {t : ℝ}

abbrev Fibre (t : ℝ) := {y // p.u y = t}

private def inverseChart (ht : Regular p t) (j : Fibre p t) : OpenPartialHomeomorph ℝ ℝ :=
  let hf := (p.smooth_u.hasStrictDerivAt (x := j.val) (by simp)).hasStrictFDerivAt_equiv
    (ht j.val j.property)
  hf.toOpenPartialHomeomorph p.u

private theorem in_source (ht : Regular p t) (j : Fibre p t) :
    j.val ∈ (inverseChart p ht j).source := by
  exact ((p.smooth_u.hasStrictDerivAt (x := j.val) (by simp)).hasStrictFDerivAt_equiv
    (ht j.val j.property)).mem_toOpenPartialHomeomorph_source

structure Band (t : ℝ) where
  low : ℝ
  high : ℝ
  positive : 0 < low
  centre : t ∈ Ioo low high
  a : Fibre p t → ℝ → ℝ
  start : ∀ j, a j t = j.val
  smooth : ∀ j, ContDiffOn ℝ ∞ (a j) (Ioo low high)
  regular : ∀ u ∈ Ioo low high, Regular p u
  right : ∀ u ∈ Ioo low high, ∀ j, p.u (a j u) = u
  distinct : ∀ u ∈ Ioo low high, Function.Injective fun j => a j u
  cover : ∀ u ∈ Ioo low high, ∀ x, p.u x = u → ∃ j, a j u = x

set_option maxHeartbeats 1000000 in
theorem regular_band (ht : 0 < t) (hr : Regular p t) : Nonempty (Band p t) := by
  classical
  let _ : Fintype (Fibre p t) := (finite_level p ht hr).fintype
  let e := inverseChart p hr
  let a : Fibre p t → ℝ → ℝ := fun j => (e j).symm
  have H (j : Fibre p t) : ⇑(e j) = p.u := rfl
  have hs (j : Fibre p t) : j.val ∈ (e j).source := in_source p hr j
  have hstart (j : Fibre p t) : a j t = j.val := by
    have h := (e j).left_inv (hs j)
    rw [H j,j.property] at h
    exact h
  have htgt (j : Fibre p t) : t ∈ (e j).target := by
    have h := (e j).map_source (hs j)
    rwa [H j,j.property] at h
  have hc (j : Fibre p t) : ContinuousAt (a j) t := (e j).continuousAt_symm (htgt j)
  have hgood : ∀ᶠ u in 𝓝 t, ∀ j, u ∈ (e j).target ∧ deriv p.u (a j u) ≠ 0 := by
    refine eventually_all.mpr fun j => Filter.Eventually.and
      ((e j).open_target.mem_nhds (htgt j)) ?_
    exact ((p.smooth_u.continuous_deriv (by simp)).continuousAt.comp (hc j)).eventually_ne
      (by rw [Function.comp_apply,hstart]; exact hr _ j.property)
  have hi : ∀ᶠ u in 𝓝 t, Function.Injective fun j => a j u := by
    suffices ∀ᶠ u in 𝓝 t, ∀ j k, a j u = a k u → j = k from
      this.mono fun _ h _ _ h' => h _ _ h'
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j = k
    · exact Eventually.of_forall fun _ _ => h
    have hne : a j t - a k t ≠ 0 := by
      rw [hstart,hstart,sub_ne_zero]
      exact fun he => h (Subtype.ext he)
    exact ((ContinuousAt.sub (hc j) (hc k)).eventually_ne hne).mono
      fun _ hz he => (hz (sub_eq_zero.mpr he)).elim
  let U := ⋃ j : Fibre p t, (e j).source
  have hU : IsOpen U := isOpen_iUnion fun j => (e j).open_source
  have hk : IsCompact (p.u '' (Icc 0 c.L \ U)) :=
    (isCompact_Icc.diff hU).image p.smooth_u.continuous
  have hn : t ∉ p.u '' (Icc 0 c.L \ U) := by
    rintro ⟨x,hx,h⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨x,h⟩,hs _⟩)
  have hcover : ∀ᶠ u in 𝓝 t, ∀ x, p.u x = u → ∃ j, a j u = x := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn,lt_mem_nhds ht] with u hu hp
    intro x hx
    have h : x ∈ U := by_contra fun h' => hu
      ⟨x,⟨Ioo_subset_Icc_self (positive_preimage p hp hx),h'⟩,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have eq := (e j).left_inv hj
    rw [H j,hx] at eq
    exact ⟨j,eq⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((hgood.and hi).and hcover)
  let low := max (t/2) (t-δ)
  have hsub : Ioo low (t+δ) ⊆ Metric.ball t δ := by
    intro u hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [(le_max_right (t/2) (t-δ)).trans_lt hu.1],by linarith [hu.2]⟩
  have hband u hu := hd (hsub (show u ∈ Ioo low (t+δ) from hu))
  refine ⟨⟨low,t+δ,lt_max_of_lt_left (half_pos ht),
    ⟨max_lt (half_lt_self ht) (sub_lt_self t hδ),lt_add_of_pos_right _ hδ⟩,a,hstart,?_,?_,?_,
    fun u hu => (hband u hu).1.2,fun u hu => (hband u hu).2⟩⟩
  · intro j u hu
    have hj := (hband u hu).1.1 j
    have hf := (p.smooth_u.hasStrictDerivAt (x := a j u) (by simp)).hasStrictFDerivAt_equiv hj.2
    exact ((e j).contDiffAt_symm hj.1 hf.hasFDerivAt p.smooth_u.contDiffAt).contDiffWithinAt
  · intro u hu x hx
    obtain ⟨j,rfl⟩ := (hband u hu).2 x hx
    exact ((hband u hu).1.1 j).2
  · intro u hu j
    exact (e j).right_inv ((hband u hu).1.1 j).1

end SingleControl.Inlet
