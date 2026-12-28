module
public import SingleControl.ClearanceBridgeVaryPhase

/-! # Tracking consecutive normalized fields with a common comparison bound -/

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

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}

variable {L a b : ℝ}

/-- Successive comparisons have the same time budget as one comparison
over the whole interval. -/
theorem add_budget (L ε a b : ℝ) :
    gronwallBound (gronwallBound 0 L ε a) L ε b = gronwallBound 0 L ε (a+b) := by
  by_cases hl : L = 0
  · rw [hl,gronwallBound_K0,gronwallBound_K0]
    ring
  simp only [gronwallBound_of_K_ne_0 hl,mul_add L a b,Real.exp_add]
  ring

theorem estimate (hY : ProfileLift p Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω)
    (hp : ∀ t ∈ Ico 0 (a+b), phase g hY t x ∉ inlet c)
    (hq : ∀ t ∈ Ico 0 b, phase k hY t y ∉ inlet c)
    (h : ∀ u ∈ closure Ω, ∀ v ∈ closure Ω,
      ‖velocity k u - velocity g v‖ ≤ L*‖u-v‖ + ε)
    (hd : dist y (phase g hY a x) ≤ δ) :
    dist (phase k hY b y) (phase g hY (a+b) x) ≤ gronwallBound δ L ε b := by
  let f (t : ℝ) := phase k hY t y - phase g hY (a+t) x
  let f' (t : ℝ) := velocity k (phase k hY t y) - velocity g (phase g hY (a+t) x)
  have hc : Continuous f :=
    ((phase_continuous k hY).comp (continuous_id.prodMk continuous_const)).sub
      ((phase_continuous g hY).comp ((continuous_const.add continuous_id).prodMk continuous_const))
  have hk (t) (ht : t ∈ Ico 0 b) : phase k hY t y ∈ closure Ω :=
    phase_valid hY hy ht.1 (fun r hr => hq r ⟨hr.1,hr.2.trans ht.2⟩)
  have hg (t) (ht : t ∈ Ico 0 b) : phase g hY (a+t) x ∈ closure Ω :=
    phase_valid hY hx (add_nonneg ha ht.1)
      (fun r hr => hp r ⟨hr.1,hr.2.trans (add_lt_add_right ht.2 a)⟩)
  have hf (t) (ht : t ∈ Ico 0 b) : HasDerivAt f (f' t) t := by
    have hv := (phase_deriv hY g (hg t ht)).scomp t ((hasDerivAt_id' t).const_add a)
    simp only [one_smul] at hv
    exact (phase_deriv hY k (hk t ht)).sub hv
  have hd' : ‖f 0‖ ≤ δ := by simpa only [f,start,add_zero,dist_eq_norm] using hd
  have hv := norm_le_gronwallBound_of_norm_deriv_right_le hc.continuousOn
    (fun t ht => (hf t ht).hasDerivWithinAt) hd'
    (fun t ht => h _ (hk t ht) _ (hg t ht)) b (right_mem_Icc.mpr hb)
  simpa only [f,dist_eq_norm,sub_zero] using hv

theorem Family.near (h : Family F) (i : A) (he : 0 < ε) :
    ∃ U : Set A, IsOpen U ∧ i ∈ U ∧ ∀ j ∈ U, ∀ x ∈ closure Ω,
      ‖velocity (F j) x - velocity (F i) x‖ < ε := by
  let V (q : A × (closure Ω)) := velocity (F q.1) q.2 - velocity (F i) q.2
  have hv : Continuous V := Continuous.sub h
    ((show Continuous _ from h).comp (continuous_const.prodMk continuous_snd))
  let P := {q | ‖V q‖ < ε}
  have hi : ({i} : Set A) ×ˢ (univ : Set (closure Ω)) ⊆ P := by
    rintro ⟨_,x⟩ ⟨rfl,_⟩
    simpa [P,V] using he
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp dom.bounded.isCompact_closure
  obtain ⟨U,W,hU,_,hu,hw,huw⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt hv.norm continuous_const) hi
  exact ⟨U,hU,hu (mem_singleton i),fun j hj x hx => @huw (j,⟨x,hx⟩) ⟨hj,hw (mem_univ _)⟩⟩

end SingleControl.ClearanceBridge.Vary
