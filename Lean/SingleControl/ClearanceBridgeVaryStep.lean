module
public import SingleControl.ClearanceBridgeVaryCover

/-! # One partition step before first contact with the inlet -/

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

variable {L e a b : ℝ}

theorem step (hY : ProfileLift p Y) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1)
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, phase g hY t x ∉ inlet c)
    (hL : 0 ≤ L) (he : 0 < e)
    (hclear : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      dist z (phase g hY t x) ≤ gronwallBound 0 L e 1 → z ∉ inlet c)
    (h : 0 < b → ∀ u ∈ closure Ω, ∀ v ∈ closure Ω,
      ‖velocity k u - velocity g v‖ ≤ L*‖u-v‖ + e)
    (hd : dist y (phase g hY a x) ≤ gronwallBound 0 L e a) :
    (∀ r ∈ Icc 0 b, phase k hY r y ∉ inlet c) ∧
      dist (phase k hY b y) (phase g hY (a+b) x) ≤ gronwallBound 0 L e (a+b) := by
  rcases eq_or_lt_of_le hb with rfl | hb'
  · rw [start,add_zero]
    refine ⟨?_,hd⟩
    have ht' : a ≤ 1 := by simpa using ht
    have hs := hclear _ ⟨ha,ht'⟩ y (hd.trans (gronwallBound_mono le_rfl he.le hL ht'))
    simpa [start] using hs
  have track (r) (hr : r ∈ Icc 0 b) (hq : ∀ z ∈ Ico 0 r, phase k hY z y ∉ inlet c) :
      dist (phase k hY r y) (phase g hY (a+r) x) ≤ gronwallBound 0 L e (a+r) := by
    rw [← add_budget]
    exact estimate hY ha hr.1 hx hy (fun z hz =>
      hp z ⟨hz.1,hz.2.le.trans ((add_le_add le_rfl hr.2).trans ht)⟩) hq (h hb') hd
  have safe : ∀ r ∈ Icc 0 b, phase k hY r y ∉ inlet c := by
    intro r hr hbad
    let P := Icc 0 b ∩ (fun t => phase k hY t y) ⁻¹' inlet c
    have hc : IsCompact P := isCompact_Icc.inter_right
      ((Signed.inlet_closed c).preimage
        ((phase_continuous k hY).comp (continuous_id.prodMk continuous_const)))
    obtain ⟨s,hs,hm⟩ := hc.exists_isMinOn ⟨r,hr,hbad⟩ continuous_id.continuousOn
    have h₁ := (add_le_add le_rfl hs.1.2).trans ht
    refine hclear (a+s) ⟨add_nonneg ha hs.1.1,h₁⟩ _
      ((track s hs.1 ?_).trans (gronwallBound_mono le_rfl he.le hL h₁)) hs.2
    intro u hu hu'
    exact hu.2.not_ge (hm (show u ∈ P from ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,hu'⟩))
  exact ⟨safe,track _ (right_mem_Icc.mpr hb) (fun r hr => safe r (Ico_subset_Icc_self hr))⟩

end SingleControl.ClearanceBridge.Vary
