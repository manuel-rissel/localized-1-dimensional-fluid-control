module
public import SingleControl.SignedGridLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reducing the boundary theorem to the physical signed mesh limit -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}


open SingleControl.JointWall (Available)

/-- A last analytic step. The grid plan already includes all spatial,
passive PDE and physical word data, for every amplitude bound. -/
def OnGrid : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c}
    {L δ R t u τ : ℝ} {f : Frame L} {B₀ : Inlet.Band p t}
    {I U : Set ℝ} {F : Finset (Probe I)}
    {q : Window B₀ U u} {e : Persistent dom B₀ F U} {j : Inlet.Fibre p t}
    {ψ : ℝ → ℝ} (tube : Tube f A E δ) (v₀ : Setup f c p p.u)
    (a : Aligned f c v₀.θ) (band : Band f (interior A) E δ R)
    (y : Cone.Rough.BoundaryData c),
    Inlet.Trace c (copies dom B₀ F j u ψ) →
    ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ →
    (∀ {b : ℝ → ℝ} (prep : Calibration.Preparation b) (O : ℝ),
      ∃ (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
        (M N gain lo hi B J : ℝ),
        GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O) →
    Available dom c v₀.Y₀ p.u (copies dom B₀ F j u ψ)

theorem OnGrid.copies (build : OnGrid) (dom : Domain (interior A) Γ)
    (hA : closure (interior A) = A) (hy : ProfileLift p Y) (B₀ : Inlet.Band p t) :
    CopiesAvailable dom p Y B₀ := by
  obtain ⟨L,f,E,δ,R,v₀,rfl,band,tube,a,hθ,hL⟩ := centered_data dom hA hy (Inlet.inlet_trace p)
  apply copies_of_windows
  intro I F hf U e u q j
  obtain ⟨r,s,hu,hq,hplan⟩ := grid_plan tube v₀ a band hθ hL q e j hf
    (τ := Real.pi/4) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨r,s,hu,hq,fun ψ hψ _ hp => ?_⟩
  have hsig := (stable_window e q j).trace hψ (hp.trans (image_mono hq))
  exact build tube v₀ a band _ hsig (Cone.Inlet.trace_Lp hsig).coeFn_toLp (hplan ψ hψ hp)

theorem OnGrid.boundary (build : OnGrid) : SingleControl.Wall.BoundaryStatement := by
  apply boundary_of_copies
  intro Ω Γ dom c p Y hy t B
  have he : interior (closure Ω) = Ω := Subset.antisymm (Chart.regular_open dom)
    (dom.isOpen.interior_eq.symm.subset.trans (interior_mono subset_closure))
  generalize h : closure Ω = A at he
  subst Ω
  exact build.copies dom h hy B

end SingleControl.Signed
