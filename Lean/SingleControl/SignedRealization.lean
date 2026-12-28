module
public import SingleControl.SignedRealizationCompact

/-! # Physical realization of a single signed trace on the selected band -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}

theorem Stable.identify {dom : Domain Ω Γ} {t : ℝ} {B : Inlet.Band p t} {i : Inlet.Fibre p t}
    {L : Finset (Probe I)} {u a b : ℝ} (h : Stable dom B L i u a b)
    {ψ g : ℝ → ℝ} (hp : tsupport ψ ⊆ B.a i '' Ioo a b)
    (hg : Reflection.Copied B i I.φ (Separate.Y dom p) (V dom p) L a b ψ g) :
    g = copies dom B L i u ψ := by
  funext y
  by_cases hy : p.u y ∈ Ioo a b
  · obtain ⟨j,hj⟩ := B.cover _ (h.inside hy) y rfl
    have h₁ := hg.1 _ hy j
    have h₂ := h.values hp j hy
    have he : g (B.a j (p.u y)) = copies dom B L i u ψ (B.a j (p.u y)) := by
      by_cases ht : B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L (p.u y)
      · exact (h₁.1 ht).trans (h₂.1 ht).symm
      exact (h₁.2 ht).trans (h₂.2 ht).symm
    rwa [hj] at he
  exact (hg.2 y hy).trans (h.off hp hy).symm

/-- The smaller interval is fixed before choosing the target trace. All tied
branches receive the signed copy with the actual relative orientation. -/
theorem single_with_trace (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z)
    {t : ℝ} {B : Inlet.Band p t} {i : Inlet.Fibre p t} {L : Finset (Probe I)} {l r : ℝ}
    (hs : B.Selected i I.φ (Separate.Y dom p) (V dom p) L l r) (u : ℝ) (hu : u ∈ Ioo l r) :
    ∃ a b, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ ψ g : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ B.a i '' Ioo a b →
        Reflection.Copied B i I.φ (Separate.Y dom p) (V dom p) L a b ψ g →
        Inlet.Trace c g ∧ JointWall.Available dom c Z I.φ g := by
  have he : interior (closure Ω) = Ω := Subset.antisymm (Chart.regular_open dom)
    (dom.isOpen.interior_eq.symm.subset.trans (interior_mono subset_closure))
  generalize h : closure Ω = A at he
  subst Ω
  have e : Persistent dom B L (Ioo l r) :=
    ⟨hs.inside,hs.weights,fun k j s hs₁ s' hs₂ =>
      ⟨fun h => (hs.complete k j s hs₁ h).1 s' hs₂ L,
       fun h => (hs.complete k j s' hs₂ h).1 s hs₁ L⟩⟩
  let : Live I B i (Ioo l r) := ⟨hs.live⟩
  obtain ⟨q⟩ := window_exists B isOpen_Ioo hs.inside hu
  obtain ⟨P,f,E,δ,R,v₀,rfl,band,tube,a,hθ,hL⟩ := Signed.centered_data dom h hZ I.trace
  obtain ⟨a₀,b₀,h₀,hq,hplan⟩ := grid_plan tube v₀ a band hθ hL q e i
    (τ := Real.pi/4) (by positivity) (by linarith [Real.pi_pos])
  have hi := hq.trans q.sub
  have hstable : Stable dom B L i u a₀ b₀ :=
    ⟨hi.trans hs.inside,h₀,fun j v hv => e.tied i j u hu v (hi hv)⟩
  refine ⟨a₀,b₀,h₀,hi,?_⟩
  intro ψ g hψ _ hp hg
  rw [hstable.identify hp hg]
  have hs' := hstable.trace hψ hp
  exact ⟨hs',CompactGrid.onGrid (Clocked.compact physical_clock) tube v₀ a band _ hs'
    (Cone.Inlet.trace_Lp hs').coeFn_toLp (hplan ψ hψ hp)⟩

theorem single (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z)
    {t : ℝ} {B : Inlet.Band p t} {i : Inlet.Fibre p t} {L : Finset (Probe I)} {l r : ℝ}
    (hs : B.Selected i I.φ (Separate.Y dom p) (V dom p) L l r) (u : ℝ) (hu : u ∈ Ioo l r) :
    ∃ a b, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ ψ g : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ B.a i '' Ioo a b →
        Reflection.Copied B i I.φ (Separate.Y dom p) (V dom p) L a b ψ g →
        JointWall.Available dom c Z I.φ g := by
  obtain ⟨a,b,h₀,hi,h⟩ := single_with_trace dom hZ hs u hu
  exact ⟨a,b,h₀,hi,fun ψ g hψ hc hp hg => (h ψ g hψ hc hp hg).2⟩

end SingleControl.SignedRealization
