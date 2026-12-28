module
public import SingleControl.ClearanceBridgeVaryTrack

/-! # Compact families of moving backward observations -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

def advance (W : A → Plane → Plane) (q : A × Plane) := (q.1,W q.1 q.2)

structure Act (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p)
    (D : Set (A × Plane)) (W : A → Plane → Plane) : Prop where
  area : ∀ i, MeasurePreserving (W i) volume volume
  stays : ∀ i x, (i,x) ∈ D → x ∈ Ω → W i x ∈ Ω
  links : ∀ l v : A → Cut.Passage Ω, (∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D) →
    (∀ i, (v i).active = (l i).active) →
    (∀ i, EqOn (v i).back (W i ∘ (l i).back) (l i).active) → Link dom c Y I.φ l v

def Act.passage (h : Act dom p Y I D W) (l : A → Cut.Passage Ω)
    (hm : ∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D) (i : A) : Cut.Passage Ω where
  active := (l i).active
  back := W i ∘ (l i).back
  meas := (l i).meas
  area := (h.area i).comp (l i).area
  stays := fun x hx => h.stays i _ (hm i x hx) ((l i).stays hx)

theorem Act.comp (h : Act dom p Y I D W) (h' : Act dom p Y I (advance W '' D) U) :
    Act dom p Y I D (fun i => U i ∘ W i) := by
  refine ⟨fun i => (h'.area i).comp (h.area i),?_,?_⟩
  · intro i x hx hi
    exact h'.stays i _ (mem_image_of_mem (advance W) hx) (h.stays i x hx hi)
  intro l v hm ha hb
  let r := h.passage l hm
  exact (h.links l r hm (fun _ => rfl) (fun _ _ _ => rfl)).comp
    (h'.links r v (fun i x hx => mem_image_of_mem (advance W) (hm i x hx)) ha hb)

theorem Act.of_approx
    (ha : ∀ i, MeasurePreserving (W i) volume volume)
    (hs : ∀ i x, (i,x) ∈ D → x ∈ Ω → W i x ∈ Ω)
    (h : ∀ δ > 0, ∃ U, Act dom p Y I D U ∧
      ∀ i x, (i,x) ∈ D → dist (U i x) (W i x) ≤ δ) : Act dom p Y I D W := by
  refine ⟨ha,hs,?_⟩
  intro l v hm hv hb
  apply Link.limit
  intro δ hδ
  obtain ⟨U,hU,hd⟩ := h δ hδ
  refine ⟨hU.passage l hm,hU.links _ _ hm (fun _ => rfl) (fun _ _ _ => rfl),?_⟩
  intro i
  refine ⟨(hv i).symm,?_⟩
  intro x hx
  rw [hb i hx]
  exact hd i _ (hm i x hx)

theorem Act.identity (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p)
    (D : Set (A × Plane)) : Act dom p Y I D (fun _ => id) := by
  refine ⟨fun _ => MeasurePreserving.id _,fun _ _ _ hx => hx,?_⟩
  intro l v _ hv hb
  apply Link.limit
  intro δ hδ
  refine ⟨l,Link.refl _ _ _ _ _,?_⟩
  intro i
  refine ⟨(hv i).symm,?_⟩
  intro x hx
  rw [hb i hx,Function.comp_apply,id_eq,dist_self]
  exact hδ.le

variable {ψ : Plane → ℝ} {g : Extension.Flow (closure Ω) ψ}

omit [TopologicalSpace A] in
theorem signed_stay (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c))
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ (-t) x ∉ inlet c)
    (dom : Domain Ω Γ) :
    ∀ i x, (i,x) ∈ D → x ∈ Ω → g.Φ (-S i) x ∈ Ω :=
  fun i x hx => (preserve dom hg (interval (fun t ht => hp i t ht x hx) (hS i)) (hi i x hx)).2

theorem Runs.act [CompactSpace A] [T2Space A]
    (h : Runs dom c Y I.φ g) (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c))
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 < S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ (-t) x ∉ inlet c) :
    Act dom p Y I D (fun i => g.Φ (-S i)) :=
  ⟨fun i => (Switched.generator g le_rfl).area (-S i),signed_stay hg hi (fun i => (hS i).le) hp dom,
    fun l v hm hv hb => h S hs hS D hD hp l v hv hb hm⟩

end SingleControl.ClearanceBridge.Vary
