module
public import SingleControl.Arclength

/-! # From a tied class to parallel arclength coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Inlet.Band
open Set LocalizedBoundary.Spatial Planar.ArcControl SingleControl.Rigidity

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t l r : ℝ}
  {B : Band p t} {i j : Fibre p t} {P : Type} {V : P → ℝ → ℝ × ℝ} {Y : ℝ → ℝ}

theorem contains_interval (B : Band p t) (i : Fibre p t) (hlr : l < r)
    (hs : Ioo l r ⊆ Ioo B.low B.high) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ B.a i '' Ioo l r := by
  obtain ⟨u,hlu,hur⟩ := exists_between hlr
  obtain ⟨v,huv,hvr⟩ := exists_between hur
  have hi : Icc u v ⊆ Ioo l r := fun _ hx => ⟨hlu.trans_le hx.1,hx.2.trans_lt hvr⟩
  have hu := hi (left_mem_Icc.mpr huv.le)
  have hv := hi (right_mem_Icc.mpr huv.le)
  have hc := (B.smooth i).continuousOn.mono (hi.trans hs)
  have hn : B.a i u ≠ B.a i v := by
    intro he
    have he' := congrArg p.u he
    rw [B.right _ (hs hu), B.right _ (hs hv)] at he'
    exact huv.ne he'
  rcases hn.lt_or_gt with h|h
  · exact ⟨_,_,h,Ioo_subset_Icc_self.trans ((intermediate_value_Icc huv.le hc).trans (image_mono hi))⟩
  · exact ⟨_,_,h,Ioo_subset_Icc_self.trans ((intermediate_value_Icc' huv.le hc).trans (image_mono hi))⟩

/-- All quantities here are evaluated on the original arclength arcs. -/
structure Parallel (p : Densities c) (Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ) (a b d : ℝ) : Prop where
  interval : a < b
  inside : Ioo a b ⊆ Ioo 0 c.L
  shifted : ∀ s ∈ Ioo a b, s+d ∈ Ioo 0 c.L
  nonzero : d ≠ 0
  heights : ∀ s ∈ Ioo a b, p.u (s+d) = p.u s
  slopes : ∀ s ∈ Ioo a b, deriv p.u (s+d) = deriv p.u s
  tangential : ∀ s ∈ Ioo a b, Y (s+d) = Y s
  probes : ∀ s ∈ Ioo a b, ∀ k, V k (s+d) = V k s

theorem Copies.parallel (h : B.Copies i j Y V l r) (hlr : l < r)
    (hs : Ioo l r ⊆ Ioo B.low B.high) (hne : i ≠ j) :
    ∃ a b d, Parallel p Y V a b d := by
  obtain ⟨a,b,hab,hi⟩ := B.contains_interval j hlr hs
  obtain ⟨d,hd⟩ := h.offset
  have hm {s} (hx : s ∈ Ioo a b) :
      ∃ u ∈ Ioo l r, s = B.a j u ∧ s+d = B.a i u := by
    obtain ⟨u,hu,rfl⟩ := hi hx
    exact ⟨u,hu,rfl,(hd _ hu).symm⟩
  have hp (k : Fibre p t) {u} (hu : u ∈ Ioo l r) : B.a k u ∈ Ioo 0 c.L :=
    positive_preimage p (B.positive.trans (hs hu).1) (B.right _ (hs hu) k)
  refine ⟨a,b,d,hab,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hx
    obtain ⟨u,hu,he,_⟩ := hm hx
    rw [he]
    exact hp _ hu
  · intro s hx
    obtain ⟨u,hu,_,he⟩ := hm hx
    rw [he]
    exact hp _ hu
  · intro he
    obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hlr
    exact hne (B.distinct u (hs hu) (by simpa [he] using hd u hu))
  · intro s hx
    obtain ⟨u,hu,h₀,h₁⟩ := hm hx
    rw [h₁,h₀,B.right _ (hs hu),B.right _ (hs hu)]
  · intro s hx
    obtain ⟨u,hu,h₀,h₁⟩ := hm hx
    rw [h₁,h₀,h.slopes _ hu]
  · intro s hx
    obtain ⟨u,hu,h₀,h₁⟩ := hm hx
    rw [h₁,h₀,h.tangential _ hu]
  · intro s hx k
    obtain ⟨u,hu,h₀,h₁⟩ := hm hx
    rw [h₁,h₀,h.all_probes _ hu]

/-- If the wall has no matching translated subarcs for the test family,
one finite list suffices to separate all branches on a common subband. -/
theorem separates_of_no_parallel (B : Band p t) (hY : ContinuousOn Y (Ioo 0 c.L))
    (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L))
    (hno : ∀ a b d, ¬ Parallel p Y V a b d) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo B.low B.high ∧ ∃ L : Finset P, ∀ i j,
      (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
      ∀ s ∈ Ioo l r, B.Tied i j Y V L s → i = j := by
  obtain ⟨a,b,hab,hs,L,h⟩ := B.standard_selection hY hV
  refine ⟨a,b,hab,hs,L,fun i j => ⟨(h i j).1,?_⟩⟩
  intro s ht he
  by_contra hn
  obtain ⟨u,v,d,hp⟩ := (((h i j).2 s ht).mp he).parallel hab hs hn
  exact hno _ _ _ hp

end SingleControl.Inlet.Band
