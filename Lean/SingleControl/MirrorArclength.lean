module
public import SingleControl.MirrorNormal
import Boundary.Arc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A reflection reverses oriented arclength on any invariant wall arc -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {S : Mirror} {x a b : ℝ} {τ : ℝ → ℝ}

private theorem parameter_continuous {I K : Set ℝ} (ho : IsOpen I) (hs : I ⊆ K)
    (hk : IsCompact K) {f g : ℝ → Plane}
    (hf : Continuous f) (hg : Continuous g) (hi : InjOn f K)
    (hm : MapsTo τ I I) (he : ∀ y ∈ I, f (τ y) = g y) (hx : x ∈ I) :
    ContinuousAt τ x := by
  intro U hu
  obtain ⟨A,ha,hopen,h₀⟩ := mem_nhds_iff.mp hu
  have hcl := ((hk.diff hopen).image hf).isClosed
  have hn : g x ∈ (f '' (K \ A))ᶜ := by
    rintro ⟨y,⟨hy,hny⟩,hey⟩
    exact hny ((hi hy (hs (hm hx)) (hey.trans (he x hx).symm)).symm ▸ h₀)
  apply mem_of_superset (inter_mem (ho.mem_nhds hx)
    (hg.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hn)))
  rintro y ⟨hy,hgy⟩
  exact ha (by_contra fun h => hgy ⟨τ y,⟨hs (hm hy),h⟩,he y hy⟩)

private theorem reverse_speed {f g : ℝ → Vec} {v : Vec} (hv : ‖v‖ = 1)
    (hf : ContDiff ℝ ∞ f) (hd : HasDerivAt f v (τ x)) (hg : HasDerivAt g (-v) x)
    (hτ : ContinuousAt τ x) (he : ∀ᶠ y in 𝓝 x, f (τ y) = g y) :
    HasDerivAt τ (-1) x := by
  let A := fun y => ⟪v, f y⟫_ℝ
  let D := fun y => ⟪v, g y⟫_ℝ
  have hs : ContDiff ℝ ∞ A := contDiff_const.inner ℝ hf
  have ha : HasDerivAt A 1 (τ x) := by
    simpa [A,hv] using (hasDerivAt_const (τ x) v).inner ℝ hd
  have hd' : HasDerivAt D (-1) x := by
    simpa [D,inner_neg_right,hv] using (hasDerivAt_const x v).inner ℝ hg
  have hi : HasStrictDerivAt A 1 (τ x) := by
    simpa only [ha.deriv] using hs.hasStrictDerivAt (x := τ x) (by simp)
  have hh := (hi.to_localInverse one_ne_zero).hasDerivAt
  have hx : A (τ x) = D x := congrArg (fun w => ⟪v,w⟫_ℝ) he.self_of_nhds
  rw [hx] at hh
  apply HasDerivAt.congr_of_eventuallyEq (by
    simpa only [inv_one,one_mul] using hh.comp x hd')
  filter_upwards [he,hτ.eventually (hi.eventually_left_inverse one_ne_zero)] with y hy hh'
  simp only [Function.comp_apply,D,← hy]
  exact hh'.symm

private theorem derivatives (hx : x ∈ Planar.ArcControl.region c) :
    HasDerivAt (fun y => vectorEquiv (c.ξ y)) (turn (c.n x)) x := by
  have h := vectorEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (c.smooth.differentiable (by simp) x).hasDerivAt
  rw [← c.oriented x ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hx)]
  exact h

private theorem arc_derivative (hS : MapsTo S.act Ω Ω)
    (hs : Ioo a b ⊆ Planar.ArcControl.region c)
    (hm : MapsTo τ (Ioo a b) (Ioo a b))
    (he : ∀ y ∈ Ioo a b, c.ξ (τ y) = S.act (c.ξ y)) (hx : x ∈ Ioo a b) :
    HasDerivAt τ (-1) x := by
  have hn := normal_image hS (hs hx) (hs (hm hx)) (he x hx)
  have hc : Continuous S.act :=
    vectorEquiv.symm.continuous.comp
      ((S.L.continuous.comp (vectorEquiv.continuous.sub continuous_const)).add continuous_const)
  have ht := parameter_continuous isOpen_Ioo (hs.trans
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (isCompact_Icc.union isCompact_Icc) c.smooth.continuous (hc.comp c.smooth.continuous)
      c.inj hm he hx
  have hd := (S.L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    ((derivatives (hs hx)).sub_const S.o)).add_const S.o
  let g := fun y => S.L (vectorEquiv (c.ξ y) - S.o) + S.o
  have hd' : HasDerivAt g (-turn (c.n (τ x))) x := by
    rw [hn,← S.anti]
    exact hd
  apply reverse_speed ((Arc.turn_norm _).trans (arc_unit (hs (hm hx))))
    (vectorEquiv.contDiff.comp c.smooth) (derivatives (hs (hm hx))) hd' ht
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  change vectorEquiv (c.ξ (τ y)) = _
  rw [he y hy,Mirror.act,vectorEquiv.apply_symm_apply]

/-- Invariance of the interval forces the additive constant as well as
the orientation. No continuity of the induced parameter map is assumed. -/
theorem reverse_arc (hS : MapsTo S.act Ω Ω) (hab : a < b)
    (hs : Ioo a b ⊆ Planar.ArcControl.region c)
    (hm : MapsTo τ (Ioo a b) (Ioo a b))
    (he : ∀ y ∈ Ioo a b, c.ξ (τ y) = S.act (c.ξ y)) :
    ∀ x ∈ Ioo a b, τ x = a + b - x := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => τ t + t) 0 x := by
    have h := (arc_derivative hS hs hm he hx).add (hasDerivAt_id' x)
    rw [neg_add_cancel] at h
    exact h
  obtain ⟨k,hk⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
  have hi : Icc a b ⊆ {z | k - z ∈ Icc a b} := by
    nth_rw 1 [← closure_Ioo hab.ne]
    refine closure_minimal ?_ (isClosed_Icc.preimage (show Continuous (fun z => k - z) from continuous_const.sub continuous_id))
    intro z hz
    change k - z ∈ Icc a b
    rw [← eq_sub_of_add_eq (show τ z + z = k from hk z hz)]
    exact Ioo_subset_Icc_self (hm hz)
  have ha : k - a ≤ b := (hi (left_mem_Icc.mpr hab.le)).2
  have hb : a ≤ k - b := (hi (right_mem_Icc.mpr hab.le)).1
  intro x hx
  exact eq_sub_of_add_eq ((show τ x + x = k from hk x hx).trans (by linarith))

end SingleControl.Reflection
