module
public import SingleControl.ClearanceBridgeVaryReady

/-! # A schedule valid simultaneously for a compact interval of amplitudes -/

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

variable {G J : ℝ → RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}


variable {lo hi : ℝ}

theorem schedules (hh : lo ≤ hi) (dom : Domain Ω Γ) (hp : IsCompact P)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hg : ReadyRange G I R d (posPath Y Z) lo hi q)
    (hj : ReturnReadyRange J I R d (negPath Y) lo hi q)
    (n : ℕ) (hM : 0 ≤ M) (N : ℝ) :
    ∃ ds : List (ℝ × ℝ), ds.length = n ∧ Valid ds ∧ Ends a ds < b ∧
      ∃ M', M ≤ M' ∧ ∀ σ ∈ Icc lo hi, ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
      (∃ z, Played (G σ) (J σ) (⇑F) a x ds z) ∧
      ∀ z, Played (G σ) (J σ) (⇑F) a x ds z → Chain Ω I Y Z R d σ q x M n z M' := by
  induction n generalizing a M N with
  | zero =>
    refine ⟨[],rfl,by simp [Valid],hab,M,le_rfl,?_⟩
    intro _ _ F _ x _
    exact ⟨⟨x,rfl⟩,fun z h => (show z = x from h).symm ▸ Chain.start⟩
  | succ n ih =>
    obtain ⟨δ,M₁,h₁⟩ := (hg hp ha hab hb M hM N).exists
    obtain ⟨hd,hb₁,hm₁,_⟩ := h₁ lo (left_mem_Icc.mpr hh)
    have ha' := add_nonneg ha hd.le
    have hp' := hM.trans hm₁
    let N₁ := N + q + M₁ * mass dom.bounded
    obtain ⟨ε,h₂⟩ := (hj hp ha' hb₁ hb M₁ hp' N₁).exists
    obtain ⟨he,hb₂,_,_⟩ := h₂ lo (left_mem_Icc.mpr hh)
    let N₂ := N₁ + q + M₁ * mass dom.bounded
    obtain ⟨ds,hl,hval,hend,M',hm',hs⟩ := ih (add_nonneg ha' he.le) hb₂ hp' N₂
    refine ⟨(δ,ε)::ds,by simp [hl],?_,hend,M',hm₁.trans hm',?_⟩
    · intro p h
      rcases List.mem_cons.mp h with rfl|hp
      · exact ⟨hd,he⟩
      · exact hval p hp
    intro σ hσ F hf x hx
    obtain ⟨⟨y,hy⟩,hy'⟩ := (h₁ σ hσ).2.2.2 F hf x hx
    have hv := (h₂ σ hσ).2.2.2
    have h₁ (w) (hw : G σ a δ (⇑F) x w) : ‖w‖ ≤ N₁ :=
      ((hy' w hw).bound dom.bounded hM).trans (add_le_add (add_le_add hx le_rfl) le_rfl)
    have h₂ (w z) (hw : G σ a δ (⇑F) x w) (hz : J σ (a+δ) ε (⇑F) w z) : ‖z‖ ≤ N₂ :=
      (((hv F hf w (h₁ w hw)).2 z hz).bound dom.bounded hp').trans
        (add_le_add (add_le_add (h₁ w hw) le_rfl) le_rfl)
    obtain ⟨w,hw⟩ := (hv F hf y (h₁ y hy)).1
    obtain ⟨z,hz⟩ := (hs σ hσ F hf w (h₂ y w hy hw)).1
    refine ⟨⟨z,y,w,hy,hw,hz⟩,?_⟩
    rintro z ⟨y,w,hy,hw,hz⟩
    exact ((hs σ hσ F hf w (h₂ y w hy hw)).2 z hz).prepend
      ⟨hm₁,y,hy' y hy,(hv F hf y (h₁ y hy)).2 w hw⟩

end SingleControl.ClearanceBridge.Vary
