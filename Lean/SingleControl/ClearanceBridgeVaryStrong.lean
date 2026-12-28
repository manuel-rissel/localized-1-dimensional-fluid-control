module
public import SingleControl.ClearanceBridgeVaryTravel

/-! # Strong estimates uniformly in travel times and final observations -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.Reset
variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow K u} {Z : Extension.Flow K' v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}

variable {G J : RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}

open SingleControl.Chart Metric

variable {E H₀ : Set Plane} {η r L ε : ℝ}
  {Q : Set (Scalar Ω)} {A : Type} {p w : A → Cut.Passage Ω} {back : Plane → Plane}

variable {S : A → ℝ} {C : A → Set Plane} {lo hi : ℝ}

variable {G' J' : ℝ → RunLeg Ω}

theorem UniformPair.strong (h : UniformPair Y Z G' J' E)
    (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty) (hc : IsCompact (⋃ i, Icc (0:ℝ) (S i) ×ˢ C i))
    (hp : ∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x ∈ C i, Z.Φ t x ∉ E)
    (hlo : 0 < lo) (hh : lo ≤ hi) (hS : ∀ i, S i ∈ Icc lo hi) (hP : IsCompact P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hQ : IsCompact Q) (hε : 0 < ε) (hι : 0 < ι)
    (hw : ∀ i, (w i).active = (p i).active) (hback : ∀ i, EqOn (w i).back (Z.Φ (-S i) ∘ (p i).back) (p i).active)
    (hstay : ∀ i, MapsTo (p i).back (p i).active (Z.Φ (-S i) ⁻¹' C i)) (N : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ width hi n < ι ∧
      ∃ ds, List.length ds = n ∧ Valid ds ∧ Ends a ds < b ∧
        ∀ i, ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
          (∃ z, Played (G' (width (S i) n)) (J' (width (S i) n)) (⇑F) a x ds z) ∧
          ∀ z, Played (G' (width (S i) n)) (J' (width (S i) n)) (⇑F) a x ds z →
            ∀ y ∈ Q, ‖(p i).operator dom.isOpen z - (w i).operator dom.isOpen y‖ < ‖x-y‖ + ε := by
  let η := ε/(4 + mass dom.bounded)
  have hm := mass_nonneg dom.bounded
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨H,hH,hi,M,hM,L,hs⟩ := sample_net dom hQ hη
  filter_upwards [h.transport dom hz he hwall hne hc hH hi hp hlo hh hS hP ha hab hb
    hM N L hη hι zero_lt_one] with n hn
  obtain ⟨hn₁,hn₂,ds,hl,hv,hd,M',_,ht⟩ := hn
  refine ⟨hn₁,hn₂,ds,hl,hv,hd,?_⟩
  intro i F hf
  have ht := ht i
  intro x hx
  refine ⟨(ht F hf x hx).1,?_⟩
  intro z hz' y hy
  obtain ⟨v,f,hf',hs',hv'⟩ := hs y hy
  have ht' := ht.estimate dom hη (hw i) (hback i) (hstay i) hf hx hz' hf' hs'
  have hw' : ‖(w i).operator dom.isOpen v - (w i).operator dom.isOpen y‖ < η := by
    rw [← map_sub]
    exact ((w i).norm_act dom.isOpen _).trans_lt ((norm_sub_rev v y).trans_lt hv')
  have heq : η*(4+mass dom.bounded) = ε := div_mul_cancel₀ _
    (ne_of_gt (show 0 < 4 + mass dom.bounded by positivity))
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((w i).operator dom.isOpen v) _).trans_lt
  linarith only [ht',hw',norm_sub_le_norm_sub_add_norm_sub x y v,hv',heq,hη]

end SingleControl.ClearanceBridge.Vary
