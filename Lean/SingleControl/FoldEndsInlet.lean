module
public import SingleControl.FoldArcs

/-! # The inlet stream, finite exceptional values and endpoint limits -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {C : ι → ℝ} {E : Set ℝ}
local notation "J" => (Switched.Stream.ψ (normalStream dom p) ∘ Arcs.ξ c)

theorem inlet_stream_continuous : Continuous J :=
  (normalStream dom p).smooth.continuous.comp c.smooth.continuous

theorem inlet_stream_anti : StrictAntiOn J (Icc 0 c.L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) inlet_stream_continuous.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(normal_spec dom p).derivative _ hx]
  exact neg_neg_of_pos (p.in_pos x hx)

theorem stream_between {x : ℝ} (hx : x ∈ Ioo 0 c.L) : J c.L < J x ∧ J x < J 0 :=
  ⟨inlet_stream_anti (Ioo_subset_Icc_self hx) ⟨c.pos.le,le_rfl⟩ hx.2,
    inlet_stream_anti ⟨le_rfl,c.pos.le⟩ (Ioo_subset_Icc_self hx) hx.1⟩

theorem constants_ne (F : Family dom p ι)
    (hc : ∀ i s, s ∈ Ioo F.a F.b → J (F.e i*s+F.d i) = F.e i*J s+C i)
    {i j : ι} (hne : i ≠ j) (he : F.e i = F.e j) : C i ≠ C j := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr F.lt
  intro h
  apply F.apart i j hne s hs s hs
  apply (inlet_stream_anti (dom := dom) (p := p)).injOn
    (Ioo_subset_Icc_self (F.inside i _ hs)) (Ioo_subset_Icc_self (F.inside j _ hs))
  rw [hc _ _ hs,hc _ _ hs,he,h]

theorem avoid_heights (he : E.Finite) : ∀ᶠ s in 𝓝[>] (0 : ℝ), J s ∉ E := by
  have ha : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ E, J s ≠ x := by
    refine he.eventually_all.mpr fun x _ => ?_
    by_cases h : J 0 = x
    · subst x
      filter_upwards [Ioo_mem_nhdsGT c.pos] with s hs
      exact (stream_between hs).2.ne
    exact (inlet_stream_continuous.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds
  exact ha.mono fun _ h hm => h _ hm rfl

/-- A limiting height lies at an endpoint if arbitrarily close to zero
one can reproduce both the inlet velocity and that height. Compactness
of the graph removes any need to select continuous inverse branches. -/
theorem end_value {g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∃ᶠ s in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo 0 c.L, p.u t = p.u s ∧ J t = g s) :
    g 0 = J 0 ∨ g 0 = J c.L := by
  have hc : IsClosed ((fun s => (p.u s,J s)) '' Icc 0 c.L) :=
    (isCompact_Icc.image (p.smooth_u.continuous.prodMk inlet_stream_continuous)).isClosed
  have ht : Tendsto (fun s => (p.u s,g s)) (𝓝[>] (0 : ℝ)) (𝓝 (p.u 0,g 0)) :=
    (p.smooth_u.continuous.prodMk hg).continuousWithinAt
  have hf' : ∃ᶠ s in 𝓝[>] (0 : ℝ), (p.u s,g s) ∈ (fun t => (p.u t,J t)) '' Icc 0 c.L := by
    refine hf.mono ?_
    rintro s ⟨t,hh,h,h'⟩
    exact ⟨t,Ioo_subset_Icc_self hh,Prod.ext h h'⟩
  obtain ⟨t,ht',he⟩ := hc.mem_of_frequently_of_tendsto hf' ht
  have hu : p.u t = p.u 0 := congrArg Prod.fst he
  have hj : J t = g 0 := congrArg Prod.snd he
  rcases ht'.1.eq_or_lt with h|h
  · exact .inl (hj.symm.trans (congrArg _ h.symm))
  rcases ht'.2.eq_or_lt with h'|h'
  · exact .inr (hj.symm.trans (congrArg _ h'))
  exact False.elim ((p.in_pos t ⟨h,h'⟩).ne' (hu.trans (p.in_off _ (by simp))))

end SingleControl.Fold
