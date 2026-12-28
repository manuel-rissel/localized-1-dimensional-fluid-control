module
public import SingleControl.FoldEndsInlet
import Mathlib.Tactic.Linarith

/-! # At most one tied branch in each orientation -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {C : ι → ℝ} {E : Set ℝ}
local notation "J" => (Switched.Stream.ψ (normalStream dom p) ∘ Arcs.ξ c)

/-- Two streams differing by constants have the same displacement from
their limiting endpoint. The strict interior bounds exclude opposite ends. -/
theorem same_end {l r a b x y : ℝ} (ha : a+x = r ∨ a+x = l) (hb : a+y = r ∨ a+y = l)
    (hx : l < b+x ∧ b+x < r) (hy : l < b+y ∧ b+y < r) : x = y := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> linarith only [ha,hb,hx.1,hx.2,hy.1,hy.2]

theorem ends_injective (F : Family dom p ι)
    (hc : ∀ i s, s ∈ Ioo F.a F.b → J (F.e i*s+F.d i) = F.e i*J s+C i)
    (he : E.Finite)
    (ht : ∀ s ∈ Ioo 0 c.L, J s ∉ E → ∃ i : ι, ∀ j : ι, ∃ t ∈ Ioo 0 c.L,
      p.u t = p.u s ∧ J t = F.e j * (F.e i * (J s - C i)) + C j) :
    Function.Injective F.e := by
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ i : ι, ∀ j : ι, ∃ t ∈ Ioo 0 c.L,
      p.u t = p.u s ∧ J t = F.e j * (F.e i * (J s - C i)) + C j := by
    filter_upwards [Ioo_mem_nhdsGT c.pos,avoid_heights (dom := dom) (p := p) he] with s hs hv
    exact ht s hs hv
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  let g (j : ι) (s : ℝ) := F.e j * (F.e i * (J s - C i)) + C j
  have hend (j : ι) : g j 0 = J 0 ∨ g j 0 = J c.L := by
    have hg : Continuous (g j) :=
      (continuous_const.mul (continuous_const.mul
        (inlet_stream_continuous.sub continuous_const))).add continuous_const
    exact end_value hg (hi.mono fun _ hs => hs j)
  obtain ⟨s,hs⟩ := hi.exists
  have hmid (j : ι) : J c.L < g j s ∧ g j s < J 0 := by
    obtain ⟨t,ht',_,hj⟩ := hs j
    change J t = g j s at hj
    exact hj ▸ stream_between (dom := dom) (p := p) ht'
  intro j k hj
  by_contra hn
  apply constants_ne F hc hn hj
  have hl := hend j
  have hm := hmid j
  simp only [g,hj] at hl hm
  exact same_end hl (hend k) hm (hmid k)

/-- A nontrivial family with injective orientation consists of precisely
the distinguished arc and one reversed arc. -/
theorem ends_pair [Nontrivial ι] (F : Family dom p ι) (hi : Function.Injective F.e) :
    Fintype.card ι = 2 ∧ ∀ j, j ≠ F.base → F.e j = -1 := by
  classical
  constructor
  · have h : (Finset.univ : Finset ι).card ≤ ({1,-1} : Finset ℝ).card := by
      refine Finset.card_le_card_of_injOn F.e ?_ hi.injOn
      intro j _
      simpa only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using F.orient j
    apply le_antisymm _ Fintype.one_lt_card
    norm_num at h
    exact h
  intro j hj
  exact (F.orient j).resolve_left fun he => hj (hi (he.trans F.e_base.symm))

end SingleControl.Fold
