module
public import SingleControl.ClearanceBridgeVaryAction

/-! # Continuous playback when prescribed durations can vanish -/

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

theorem Runs.nonnegative [CompactSpace A] [T2Space A]
    (h : Runs dom c Y I.φ g) (hg : g.Z ∈ SingleControl.Chart.sources Ω (inlet c))
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → g.Φ (-t) x ∉ inlet c) :
    Act dom p Y I D (fun i => g.Φ (-S i)) := by
  refine Act.of_approx (fun i => (Switched.generator g le_rfl).area (-S i))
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

end SingleControl.ClearanceBridge.Vary
