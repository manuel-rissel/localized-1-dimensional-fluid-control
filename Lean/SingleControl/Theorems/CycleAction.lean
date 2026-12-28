module
public import SingleControl.Theorems.CycleWeighted

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transport and zero durations with a common train_partition -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

structure Action (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p)
    (D : Set (A × Plane)) (W : A → Plane → Plane) : Prop where
  area : ∀ i, MeasurePreserving (W i) volume volume
  stays : ∀ i x, (i,x) ∈ D → x ∈ Ω → W i x ∈ Ω
  links : ∀ l v : A → Cut.Passage Ω, (∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D) →
    (∀ i, (v i).active = (l i).active) →
    (∀ i, EqOn (v i).back (W i ∘ (l i).back) (l i).active) → Route dom c Y I.φ l v

def Action.passage (h : Action dom p Y I D W) (l : A → Cut.Passage Ω)
    (hm : ∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D) (i : A) : Cut.Passage Ω where
  active := (l i).active
  back := W i ∘ (l i).back
  meas := (l i).meas
  area := (h.area i).comp (l i).area
  stays := fun x hx => h.stays i _ (hm i x hx) ((l i).stays hx)

theorem Action.comp (h : Action dom p Y I D W) (h' : Action dom p Y I (advance W '' D) U) :
    Action dom p Y I D (fun i => U i ∘ W i) := by
  refine ⟨fun i => (h'.area i).comp (h.area i),?_,?_⟩
  · intro i x hx hi
    exact h'.stays i _ (mem_image_of_mem (advance W) hx) (h.stays i x hx hi)
  intro l v hm ha hb
  let r := h.passage l hm
  exact (h.links l r hm (fun _ => rfl) (fun _ _ _ => rfl)).comp
    (h'.links r v (fun i x hx => mem_image_of_mem (advance W) (hm i x hx)) ha hb)

theorem Action.of_approx
    (ha : ∀ i, MeasurePreserving (W i) volume volume)
    (hs : ∀ i x, (i,x) ∈ D → x ∈ Ω → W i x ∈ Ω)
    (h : ∀ δ > 0, ∃ U, Action dom p Y I D U ∧
      ∀ i x, (i,x) ∈ D → dist (U i x) (W i x) ≤ δ) : Action dom p Y I D W := by
  refine ⟨ha,hs,?_⟩
  intro l v hm hv hb
  apply Route.limit
  intro δ hδ
  obtain ⟨U,hU,hd⟩ := h δ hδ
  refine ⟨hU.passage l hm,hU.links _ _ hm (fun _ => rfl) (fun _ _ _ => rfl),?_⟩
  intro i
  refine ⟨(hv i).symm,?_⟩
  intro x hx
  rw [hb i hx]
  exact hd i _ (hm i x hx)

theorem Action.identity (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p)
    (D : Set (A × Plane)) : Action dom p Y I D (fun _ => id) := by
  refine ⟨fun _ => MeasurePreserving.id _,fun _ _ _ hx => hx,?_⟩
  intro l v _ hv hb
  apply Route.limit
  intro δ hδ
  refine ⟨l,Route.refl _ _ _ _ _,?_⟩
  intro i
  refine ⟨(hv i).symm,?_⟩
  intro x hx
  rw [hb i hx,Function.comp_apply,id_eq,dist_self]
  exact hδ.le

variable {ψ : Plane → ℝ} {g : Extension.Flow (closure Ω) ψ}

theorem Play.act [CompactSpace A] [T2Space A]
    (h : Play dom c Y I.φ g) (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c))
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 < S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ (-t) x ∉ inlet c) :
    Action dom p Y I D (fun i => g.Φ (-S i)) :=
  ⟨fun i => (Switched.generator g le_rfl).area (-S i),signed_stay hg hi (fun i => (hS i).le) hp dom,
    fun l v hm hv hb => h S hs hS D hD hp l v hv hb hm⟩

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {ψ : Plane → ℝ} {g : Extension.Flow (closure Ω) ψ}

theorem Play.nonnegative [CompactSpace A] [T2Space A]
    (h : Play dom c Y I.φ g) (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c))
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ (-t) x ∉ inlet c) :
    Action dom p Y I D (fun i => g.Φ (-S i)) := by
  refine Action.of_approx (fun i => (Switched.generator g le_rfl).area (-S i))
    (signed_stay hg hi hS hp dom) ?_
  intro δ hδ
  let f (q : ℝ × A × Plane) := g.Φ (-(S q.2.1 + q.1)) q.2.2
  let z (q : ℝ × A × Plane) := g.Φ (-S q.2.1) q.2.2
  let P := f ⁻¹' (inlet c)ᶜ ∩ {q | dist (f q) (z q) < δ}
  have hf : Continuous f := g.joint.continuous.comp
    (((hs.comp continuous_snd.fst).add continuous_fst).neg.prodMk continuous_snd.snd)
  have hz : Continuous z := g.joint.continuous.comp
    ((hs.comp continuous_snd.fst).neg.prodMk continuous_snd.snd)
  have ho : IsOpen P := ((Signed.inlet_closed c).isOpen_compl.preimage hf).inter
    (isOpen_lt (hf.dist hz) continuous_const)
  have hh : ({0} : Set ℝ) ×ˢ D ⊆ P := by
    rintro ⟨_,i,x⟩ ⟨rfl,hx⟩
    refine ⟨?_,?_⟩
    · simpa only [mem_preimage,mem_compl_iff,f,add_zero] using hp i (S i)
        (right_mem_Icc.mpr (hS i)) x hx
    simpa only [mem_ofPred_eq,f,z,add_zero,dist_self] using hδ
  obtain ⟨U,V,hU,_,hu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hD ho hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton _)))
  have ht (t) (h₀ : 0 ≤ t) (h₁ : t ≤ r/2) (i x) (hx : (i,x) ∈ D) : (t,i,x) ∈ P := by
    apply huv
    refine ⟨hr' ?_,hv hx⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h₀]
    exact h₁.trans_lt (half_lt_self hr)
  refine ⟨_,h.act hg hD hi (hs.add (continuous_const (y := r/2)))
    (fun i => add_pos_of_nonneg_of_pos (hS i) (half_pos hr)) ?_,?_⟩
  · intro i t hti x hx
    rcases le_total t (S i) with hle | hle
    · exact hp i t ⟨hti.1,hle⟩ x hx
    have h' := (ht (t-S i) (sub_nonneg.mpr hle)
      (sub_le_iff_le_add'.mpr hti.2) i x hx).1
    simpa only [mem_preimage,mem_compl_iff,f,add_sub_cancel] using h'
  exact fun i x hx => (ht _ (half_pos hr).le le_rfl i x hx).2.le

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {ψ : Plane → ℝ} {g : Extension.Flow (closure Ω) ψ}

theorem Reach.act [CompactSpace A] [T2Space A] (h : Reach dom c Y I.φ g.Z T)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c)) (hT : 0 < T)
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, S i ∈ Icc 0 T)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ t x ∉ inlet c) :
    Action dom p Y I D (fun i => g.Φ (S i)) := by
  refine Action.of_approx (fun i => (Switched.generator g le_rfl).area (S i)) ?_ ?_
  · intro i x hx
    refine (preserve dom hg ?_ (hi i x hx)).2
    rw [uIcc_of_le (hS i).1]
    exact fun t ht => hp i t ht x hx
  intro δ hδ
  have hc := tube_compact hD hs (fun i => (hS i).2)
  let P := {q : ℝ × A × Plane | q.1 ∈ Icc 0 (S q.2.1) ∧ q.2 ∈ D}
  let f (q : ℝ × A × Plane) := g.Φ q.1 q.2.2
  have hf : Continuous f := g.joint.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  have hw : f '' P ⊆ (inlet c)ᶜ := by
    rintro _ ⟨⟨t,i,x⟩,⟨ht,hx⟩,rfl⟩
    exact hp i t ht x hx
  obtain ⟨ε,hε,hε'⟩ := (hc.image hf).exists_thickening_subset_open
    (Signed.inlet_closed c).isOpen_compl hw
  obtain ⟨M,h⟩ := h
  obtain ⟨L,hL⟩ := Signed.common_lip dom g T
  have ht : Tendsto (fun r => gronwallBound 0 L (r*M) 1) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₀ := (gronwallBound_continuous_ε 0 L 1).comp
      (continuous_id.mul continuous_const : Continuous (fun r : ℝ => r*M))
    simpa only [Function.comp_def,Pi.mul_apply,id_eq,zero_mul,gronwallBound_ε0_δ0] using
      (h₀.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (lt_min hε hδ)))).exists
  obtain ⟨χ,B,hB,hplay,hb⟩ := h r hr
  have hh (i x) (hx : (i,x) ∈ D) := track dom hg hB hT hr hL hb (hi i x hx) (hS i)
    (fun s hs => hp i s hs x hx) (fun s hs y hy => hε' (mem_thickening_iff.mpr
      ⟨_,mem_image_of_mem f (show (s,i,x) ∈ P from ⟨hs,hx⟩),hy.trans_lt (lt_min_iff.mp hr').1⟩))
  refine ⟨_,hplay.nonnegative hB hD hi ((hs.div_const T).mul continuous_const)
    (fun i => mul_nonneg (div_nonneg (hS i).1 hT.le) (show 0 < r from hr).le)
    (fun i t ht x hx => (hh i x hx).1 t ht),?_⟩
  exact fun i x hx => (hh i x hx).2.trans (lt_min_iff.mp hr').2.le

theorem train_direction [CompactSpace A] [T2Space A]
    (hY : ProfileLift p Y) {q : ℝ → ℝ} {s : Switched.Stream}
    (hq : Direction dom p Y I q) (hw : Weighted p q s)
    (hz : EqOn g.Z (Extension.field s.ψ) (closure Ω))
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ t x ∉ inlet c) :
    Action dom p Y I D (fun i => g.Φ (S i)) := by
  obtain ⟨_,hl,T,hh,hT⟩ := bounds (hs.add (continuous_const (y := (1:ℝ))))
    (fun i => add_pos_of_nonneg_of_pos (hS i) zero_lt_one)
  have ht := hl.trans_le hh
  exact (train_approx (g := g) hY hq hw ht.le hz).act
    (Signed.positive_source (g := g) hw hz) ht hD hi hs
    (fun i => ⟨hS i,(le_add_of_nonneg_right zero_le_one).trans (hT i).2⟩) hp

end

end SingleControl.ClearanceBridge.Vary.Common
