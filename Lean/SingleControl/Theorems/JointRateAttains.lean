module
public import SingleControl.Theorems.JointRateAssembly
public import SingleControl.Theorems.JointPacketAvailable

/-! # Joint availability by a uniform physical error bound -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}

open SingleControl.Reflection SingleControl.JointWall

variable [Live I B j U] {n : ℕ} {Ψ : Fin n → ℝ → ℝ}

/-- Realization in the original one-profile family, using the same
jointly calibrated meshes as in the packet argument. -/
theorem JointPlans.attains_by_rate
    (plans : JointPlans tube v₀ a band q e j τ Ψ)
    {y : Fin n → Cone.Rough.BoundaryData c}
    (hy : ∀ i, ⇑(y i) =ᵐ[Cone.Inlet.ds c] copies dom B F j u (Ψ i)) :
    Joint.Attains dom v₀.Y₀ I.φ v₀.q y Finset.univ := by
  intro S η ε hS hη hε K₃ P _ _ _ _ _ _ X F₀ α₀ β₀ I₀ hA hβ G₀ hg
  have hi := hA.inner
  rw [sub_self] at hi
  obtain ⟨a₀,b₁,ha,hab,hb,hsup⟩ := Cone.Passive.compact_window hS hA.compact hi
  obtain ⟨s,hbs,hs⟩ := exists_between hb
  obtain ⟨K₁,⟨ℓ⟩⟩ := dom.velocity_interpolation
  obtain ⟨Z,hz⟩ := hg.response dom v₀.lift hS hA hβ X F₀
  have hc (i : Fin n) : Continuous (fun z : P × ℝ => β₀ i z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using (hβ i).joint 0
  obtain ⟨O,_,hO⟩ := joint_coefficient_bound hc 0 S
  obtain ⟨b,prep⟩ := grid_preparation
  obtain ⟨m,K,α,b₀,χ,M,N,gain,r,R,B₂,J,plan⟩ := plans prep O
  have ho := hg.idle hA hβ (ha.trans (hab.trans hbs)).le
    (hsup.trans (Ioo_subset_Ioo le_rfl hbs.le))
  exact plan.realizes_by_rate ℓ X F₀ hη hε ha hab hbs hs hA hsup hc hO
    (fun k i => ((hβ i).common k).trans hsup) hy hg ho hz

/-- Fix the physical angle with the uniform rate, then use a common
mesh for all parameters. Rescale viscosity at the end. -/
theorem JointPlans.rateList (plans : JointPlans tube v₀ a band q e j τ Ψ) :
    AvailableList dom c v₀.Y₀ I.φ (fun i => copies dom B F j u (Ψ i)) := by
  obtain ⟨b,prep⟩ := grid_preparation
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,plan⟩ := plans prep 1
  let y (i) := (Cone.Inlet.trace_Lp (plan.inlet i)).toLp _
  have hy (i) : ⇑(y i) =ᵐ[Cone.Inlet.ds c] copies dom B F j u (Ψ i) :=
    (Cone.Inlet.trace_Lp (plan.inlet i)).coeFn_toLp
  have h : Joint.Attains dom v₀.Y₀ I.φ v₀.q y Finset.univ := plans.attains_by_rate hy
  exact (h.unit v₀.lift I.trace v₀.trace hy).availableList v₀.lift

end SingleControl.SignedRealization
