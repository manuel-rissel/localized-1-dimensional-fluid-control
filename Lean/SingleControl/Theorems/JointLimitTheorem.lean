module
public import SingleControl.Theorems.JointPacketTheorem
public import SingleControl.Theorems.JointLimitAttains
public import SingleControl.Theorems.JointLimitPhysical

/-! # The packet lemma by simultaneous calibration and nonlinear convergence -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.Cone.Passive SingleControl.Reflection
open SingleControl.CollarWave SingleControl.Pulse.Cartesian
open scoped Topology ContDiff

/-- All profiles are prepared and transported together on one mesh.
The ideal kicked output then converges to the nonlinear effective solution
before the angle is sent to zero. -/
theorem packet_separation_via_joint_limit {Ω Γ : Set Plane} {c : Arcs Ω Γ}
    {p : Densities c} {I : Law p} (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z)
    {t : ℝ} {B : Inlet.Band p t} {j : Inlet.Fibre p t} {F : Finset (Probe I)} {l r : ℝ}
    (e : Persistent dom B F (Ioo l r)) (hw : ∀ s ∈ Ioo l r, B.signedWeight j I.φ s ≠ 0)
    (u : ℝ) (hu : u ∈ Ioo l r) :
    ∃ a b, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      (∃ h : Ω = interior (closure Ω), CommonCalibration Z e j u a b (closure Ω) h) ∧
      ∀ n : ℕ, ∀ ψ : Fin n → ℝ → ℝ,
        (∀ k, ContDiff ℝ ∞ (ψ k) ∧ tsupport (ψ k) ⊆ B.a j '' Ioo a b) →
        ∃ g : Fin n → ℝ → ℝ, (∀ k, Inlet.Trace c (g k)) ∧
          (∀ k, Copied B j I.φ (Separate.Y dom p) (V dom p) F a b (ψ k) (g k)) ∧
          AvailableList dom c Z I.φ g := by
  have he : interior (closure Ω) = Ω := Subset.antisymm (Chart.regular_open dom)
    (dom.isOpen.interior_eq.symm.subset.trans (interior_mono subset_closure))
  generalize h : closure Ω = A at he ⊢
  subst Ω
  let : Live I B j (Ioo l r) := ⟨hw⟩
  obtain ⟨q⟩ := window_exists B isOpen_Ioo e.inside hu
  obtain ⟨L,f,E,δ,R,v₀,rfl,band,tube,a,hθ,hL⟩ := Signed.centered_data dom h hZ I.trace
  obtain ⟨a₀,b₀,h₀,hq,hplan⟩ := joint_grid_plan tube v₀ a band hθ hL q e j
    (τ := Real.pi/4) (by positivity) (by linarith [Real.pi_pos])
  have hi := hq.trans q.sub
  have hstable : Stable dom B F j u a₀ b₀ :=
    ⟨hi.trans e.inside,h₀,fun i v hv => e.tied j i u hu v (hi hv)⟩
  refine ⟨a₀,b₀,h₀,hi,⟨rfl,?_⟩,?_⟩
  · exact ⟨L,f,E,δ,R,v₀,tube,a,band,q,inferInstance,rfl,hq,hplan⟩
  intro n ψ hψ
  let g := fun k => copies dom B F j u (ψ k)
  have ht (k) : Inlet.Trace c (g k) := hstable.trace (hψ k).1 (hψ k).2
  have plans : JointPlans tube v₀ a band q e j (Real.pi/4) ψ :=
    hplan ψ (fun k => (hψ k).1) (fun k => (hψ k).2)
  exact ⟨g,ht,fun k => ⟨fun _ hv i => hstable.values (hψ k).2 i hv,
    fun _ => hstable.off (hψ k).2⟩,plans.directList⟩

end SingleControl.SignedRealization
