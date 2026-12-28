module
public import SingleControl.Branch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Keeping the regular band in the passage to a translated arc

The parallel-arc predicate by itself places no lower bound on the slope.
For copies selected on a regular band we can retain the height interval,
so that the slope normalization for the Hopf test applies at every point.
-/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Inlet.Band

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t l r : ℝ}
    {P : Type} {Y : ℝ → ℝ} {V : P → ℝ → ℝ × ℝ}

theorem parallel_on_band {B : Band p t} {i j : Fibre p t}
    (h : B.Copies i j Y V l r) (hlr : l < r) (hs : Ioo l r ⊆ Ioo B.low B.high)
    (hne : i ≠ j) : ∃ a b d, Parallel p Y V a b d ∧
      ∀ s ∈ Ioo a b, p.u s ∈ Ioo l r := by
  obtain ⟨a,b,hab,hi⟩ := B.contains_interval j hlr hs
  obtain ⟨d,hd⟩ := h.offset
  have hne' : d ≠ 0 := by
    intro hz
    obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hlr
    exact hne (B.distinct u (hs hu) (by simpa [hz] using hd u hu))
  have hpt (s : ℝ) (hx : s ∈ Ioo a b) :
      s ∈ Ioo 0 c.L ∧ s+d ∈ Ioo 0 c.L ∧ p.u (s+d) = p.u s ∧
      deriv p.u (s+d) = deriv p.u s ∧ Y (s+d) = Y s ∧
      (∀ k, V k (s+d) = V k s) ∧ p.u s ∈ Ioo l r := by
    obtain ⟨u,hu,rfl⟩ := hi hx
    have hpos := B.positive.trans (hs hu).1
    rw [← hd u hu,B.right u (hs hu) i,B.right u (hs hu) j]
    exact ⟨positive_preimage p hpos (B.right u (hs hu) j),
      positive_preimage p hpos (B.right u (hs hu) i),rfl,h.slopes u hu,
      h.tangential u hu,h.all_probes u hu,hu⟩
  refine ⟨a,b,d,⟨hab,?_,?_,hne',?_,?_,?_,?_⟩,?_⟩
  all_goals
    intro s hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hpt s hx
    assumption

/-- This uses the existing finite selection. Only translated arcs whose
heights stay in the given band need to be ruled out. -/
theorem separation_on_band (B : Band p t) (hY : ContinuousOn Y (Ioo 0 c.L))
    (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L))
    (hno : ∀ a b d, Parallel p Y V a b d → (∀ s ∈ Ioo a b, p.u s ∈ Ioo B.low B.high) →
      False) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo B.low B.high ∧ ∃ L : Finset P, ∀ i j,
      (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
      ∀ s ∈ Ioo l r, B.Tied i j Y V L s → i = j := by
  obtain ⟨l,r,hlr,hs,L,h⟩ := B.standard_selection hY hV
  refine ⟨l,r,hlr,hs,L,fun i j => ⟨(h i j).1,?_⟩⟩
  intro s ht he
  by_contra hn
  obtain ⟨a,b,d,hp,hm⟩ := parallel_on_band (((h i j).2 s ht).mp he) hlr hs hn
  exact hno a b d hp (fun u hu => hs (hm u hu))

/-- Recentring relabels the entire finite fibre, including branches
whose orientation is negative. -/
def relabel (B : Band p t) {v : ℝ} (hv : v ∈ Ioo B.low B.high) :
    Fibre p t ≃ Fibre p v := by
  refine Equiv.ofBijective (fun i => ⟨B.a i v,B.right _ hv i⟩) ⟨?_,?_⟩
  · exact fun i j h => B.distinct _ hv (congrArg Subtype.val h)
  · rintro ⟨s,hs⟩
    obtain ⟨i,hi⟩ := B.cover _ hv s hs
    exact ⟨i,Subtype.ext hi⟩

/-- The signed packets may only be available on a smaller interval
which misses the original central height. Apply the same separation
argument there and return to the original labels. -/
theorem separation_on_subband (B : Band p t) (hlr : l < r)
    (hs : Ioo l r ⊆ Ioo B.low B.high)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L))
    (hno : ∀ a b d, Parallel p Y V a b d → (∀ s ∈ Ioo a b, p.u s ∈ Ioo l r) →
      False) :
    ∃ m n : ℝ, m < n ∧ Ioo m n ⊆ Ioo l r ∧ ∃ L : Finset P, ∀ i j,
      (EqOn (B.W i) (B.W j) (Ioo m n) ∨ ∀ s ∈ Ioo m n, B.W i s ≠ B.W j s) ∧
      ∀ s ∈ Ioo m n, B.Tied i j Y V L s → i = j := by
  obtain ⟨u,hlu,hur⟩ := exists_between hlr
  obtain ⟨v,huv,hvr⟩ := exists_between hur
  have hi : Ioo u r ⊆ Ioo l r := fun _ hx => ⟨hlu.trans hx.1,hx.2⟩
  have hi' := hi.trans hs
  let e := relabel B (hi' (show v ∈ Ioo u r from ⟨huv,hvr⟩))
  let C : Band p v := {
    low := u
    high := r
    positive := B.positive.trans (hs (show u ∈ Ioo l r from ⟨hlu,hur⟩)).1
    centre := ⟨huv,hvr⟩
    a := fun i => B.a (e.symm i)
    start := fun i => congrArg Subtype.val (e.apply_symm_apply i)
    smooth := fun i => (B.smooth (e.symm i)).mono hi'
    regular := fun s h => B.regular s (hi' h)
    right := fun s h i => B.right s (hi' h) (e.symm i)
    distinct := fun s h => (B.distinct _ (hi' h)).comp e.symm.injective
    cover := by
      intro s h x hx
      obtain ⟨j,hj⟩ := B.cover _ (hi' h) x hx
      exact ⟨e j,by simpa using hj⟩ }
  obtain ⟨m,n,hmn,hsub,L,ht⟩ := separation_on_band C hY hV
    (fun a b d hp hh => hno a b d hp (fun s h => hi (hh s h)))
  refine ⟨m,n,hmn,hsub.trans hi,L,fun i j => ?_⟩
  have he (k : Fibre p t) : C.a (e k) = B.a k := by simp [C]
  simpa only [Set.EqOn,W,Tied,Xtest,probe,he,Equiv.apply_eq_iff_eq] using ht (e i) (e j)

/-- There is always a regular band with at least two distinct occupied
branches. Its fibre may have arbitrarily many further members. -/
theorem populated_band (p : Densities c) :
    ∃ t : ℝ, ∃ B : Band p t, ∃ i j : Fibre p t, i ≠ j ∧
      ∀ u ∈ Ioo B.low B.high, B.a i u ≠ B.a j u ∧ B.W i u ≠ 0 ∧ B.W j u ≠ 0 := by
  obtain ⟨y,hy,hp,hr,_⟩ := standard_regular p
  obtain ⟨B⟩ := regular_band p hp hr
  have hd := p.smooth_u.hasStrictDerivAt (x := y) (by simp)
  have hm := Filter.image_mem_map (m := p.u) (isOpen_Ioo.mem_nhds hy)
  rw [hd.map_nhds_eq (hr y rfl)] at hm
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨v,hv,hb⟩ := exists_between hab.2
  obtain ⟨z,hz,hzv⟩ := hsub (show v ∈ Ioo a b from ⟨hab.1.trans hv,hb⟩)
  have hgt : p.u y < p.u z := hzv.symm ▸ hv
  obtain ⟨x,hx,h₁⟩ := intermediate_value_Icc hz.1.le p.smooth_u.continuous.continuousOn
    (show p.u y ∈ Icc (p.u 0) (p.u z) from
      ⟨(p.in_off 0 (by simp)).le.trans hp.le,hgt.le⟩)
  obtain ⟨w,hw,h₂⟩ := intermediate_value_Icc' hz.2.le p.smooth_u.continuous.continuousOn
    (show p.u y ∈ Icc (p.u c.L) (p.u z) from
      ⟨(p.in_off c.L (by simp)).le.trans hp.le,hgt.le⟩)
  let i : Fibre p (p.u y) := ⟨x,h₁⟩
  let j : Fibre p (p.u y) := ⟨w,h₂⟩
  have hn : i ≠ j := by
    intro he
    have hxw : x = w := congrArg Subtype.val he
    have hxz := le_antisymm hx.2 (hw.1.trans_eq hxw.symm)
    exact hgt.ne (h₁.symm.trans (congrArg p.u hxz))
  exact ⟨_,B,i,j,hn,fun u hu => ⟨fun he => hn (B.distinct u hu he),
    B.weight_ne i hu,B.weight_ne j hu⟩⟩

end SingleControl.Separate
