module
public import SingleControl.ClearanceBridgeVaryApprox
public import SingleControl.ClearanceBridgeVaryZero

/-! # Common compact-parameter realization of signed and level flows -/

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

variable {ψ : Plane → ℝ} {g : Extension.Flow (closure Ω) ψ}

theorem tube_compact (hD : IsCompact D) (hs : Continuous S) (hT : ∀ i, S i ≤ T) :
    IsCompact {q : ℝ × A × Plane | q.1 ∈ Icc 0 (S q.2.1) ∧ q.2 ∈ D} := by
  have he : {q : ℝ × A × Plane | q.1 ∈ Icc 0 (S q.2.1) ∧ q.2 ∈ D} =
      (Icc (0:ℝ) T ×ˢ D) ∩ {q | q.1 ≤ S q.2.1} := by
    ext q
    exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans (hT _)⟩,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod hD).inter_right (isClosed_le continuous_fst (hs.comp continuous_snd.fst))

theorem Approx.act [CompactSpace A] [T2Space A] (h : Approx dom c Y I.φ g.Z T)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c)) (hT : 0 < T)
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, S i ∈ Icc 0 T)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ t x ∉ inlet c) :
    Act dom p Y I D (fun i => g.Φ (S i)) := by
  refine Act.of_approx (fun i => (Switched.generator g le_rfl).area (S i)) ?_ ?_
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

theorem direction [CompactSpace A] [T2Space A]
    (hY : ProfileLift p Y) {q : ℝ → ℝ} {s : Switched.Stream}
    (hq : Direction dom p Y I q) (hw : Weighted p q s)
    (hz : EqOn g.Z (Extension.field s.ψ) (closure Ω))
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ t x ∉ inlet c) :
    Act dom p Y I D (fun i => g.Φ (S i)) := by
  obtain ⟨_,hl,T,hh,hT⟩ := bounds (hs.add (continuous_const (y := (1:ℝ))))
    (fun i => add_pos_of_nonneg_of_pos (hS i) zero_lt_one)
  have ht := hl.trans_le hh
  exact (approximate_field (g := g) hY hq hw ht.le hz).act
    (Signed.positive_source (g := g) hw hz) ht hD hi hs
    (fun i => ⟨hS i,(le_add_of_nonneg_right zero_le_one).trans (hT i).2⟩) hp

end SingleControl.ClearanceBridge.Vary
