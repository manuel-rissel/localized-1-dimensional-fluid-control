module
public import SingleControl.Theorems.JointRateTheorem

/-! # From finite-list packet separation to arbitrary signed copies -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}

/-- On a selected band every prescribed list of copies is available.
The identity with the copies produced by the packet lemma uses all branches. -/
theorem selected_copies (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z)
    {t : ℝ} {B : Inlet.Band p t} {i : Inlet.Fibre p t} {L : Finset (Probe I)} {l r : ℝ}
    (hs : B.Selected i I.φ (Separate.Y dom p) (V dom p) L l r) (u : ℝ) (hu : u ∈ Ioo l r) :
    ∃ a b, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ n, ∀ ψ g : Fin n → ℝ → ℝ,
        (∀ k, ContDiff ℝ ∞ (ψ k) ∧ tsupport (ψ k) ⊆ B.a i '' Ioo a b) →
        (∀ k, Reflection.Copied B i I.φ (Separate.Y dom p) (V dom p) L a b (ψ k) (g k)) →
        (∀ k, Inlet.Trace c (g k)) ∧ Reflection.AvailableList dom c Z I.φ g := by
  have e : Persistent dom B L (Ioo l r) :=
    ⟨hs.inside,hs.weights,fun k j s hs₁ s' hs₂ =>
      ⟨fun h => (hs.complete k j s hs₁ h).1 s' hs₂ L,
       fun h => (hs.complete k j s' hs₂ h).1 s hs₁ L⟩⟩
  obtain ⟨a,b,ha,hi,_,hw⟩ := packet_separation_via_joint_rate dom hZ (j := i) e hs.live u hu
  have hstable : Stable dom B L i u a b :=
    ⟨hi.trans hs.inside,ha,fun j v hv => e.tied i j u hu v (hi hv)⟩
  refine ⟨a,b,ha,hi,?_⟩
  intro n ψ g hψ hg
  obtain ⟨w,ht,hc,hr⟩ := hw n ψ hψ
  have he : g = w := funext fun k =>
    (hstable.identify (hψ k).2 (hg k)).trans (hstable.identify (hψ k).2 (hc k)).symm
  rw [he]
  exact ⟨ht,hr⟩

theorem one_from_packets (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z)
    {t : ℝ} {B : Inlet.Band p t} {i : Inlet.Fibre p t} {L : Finset (Probe I)} {l r : ℝ}
    (hs : B.Selected i I.φ (Separate.Y dom p) (V dom p) L l r) (u : ℝ) (hu : u ∈ Ioo l r) :
    ∃ a b, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ ψ g : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ B.a i '' Ioo a b →
        Reflection.Copied B i I.φ (Separate.Y dom p) (V dom p) L a b ψ g →
        JointWall.Available dom c Z I.φ g := by
  obtain ⟨a,b,h₀,hi,h⟩ := selected_copies dom hZ hs u hu
  refine ⟨a,b,h₀,hi,?_⟩
  intro ψ g hψ _ hp hg
  exact Reflection.AvailableList.single hZ
    (h 1 (fun _ => ψ) (fun _ => g) (fun _ => ⟨hψ,hp⟩) (fun _ => hg)).2

end SingleControl.SignedRealization
