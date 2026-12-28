module
public import SingleControl.SignedGridPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A single subsequence for all frozen wall loads and the old vorticity -/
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
    {L δ θ t h u τ T M N α l gain lo hi B B₁ J O R D : ℝ}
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


variable (g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h)

def GridTrial.Q : Scalar (interior A) →L[ℝ] Scalar (interior A) :=
  g.applied.v.operator dom.isOpen

def GridTrial.packet := g.Q g.source.unit

def GridTrial.support (_g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h) :=
  CollarWave.survivors dom m (W.map (q.run e a band (gain*h)))
  (G.map (q.run e a band (gain*h))) α b₀ T (gain*h)

def GridTrial.shift (_g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h) :=
  CollarWave.delivery dom m (W.map (q.run e a band (gain*h)))
  (G.map (q.run e a band (gain*h))) α b₀ T (gain*h)

theorem GridTrial.step :
    Motion.Step (interior A) g.support g.applied.v.active g.shift (M*(gain*h)) :=
  g.applied.executes.step

theorem GridTrial.moves (z : Scalar (interior A)) :
    Motion.Moves g.support g.applied.v.active g.shift z (g.Q z) :=
  g.applied.executes.acts z

theorem GridPlan.expansion
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hh : ∀ n, 0 < η n) (he : Tendsto η atTop (𝓝 0))
    (d : ∀ n, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D (η n)) :
    Calibration.Expansion A η (fun n => (d n).support) (fun n => (d n).shift)
      (drift dom m α b₀ T gain) :=
  applied_expansion (w := q.wall e a) (W := W) (G := G) tube band plan.gain_pos hh he
    (fun n => (d n).applied)

theorem GridPlan.incoming
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hT : 0 < T) (he : Tendsto η atTop (𝓝[>] 0))
    (d : ∀ n, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D (η n)) :
    ∃ (z : Calibration.Wall L) (p : ℕ → ℕ), StrictMono p ∧
      ‖z‖ ≤ Calibration.correctionConstant gain M B J lo hi * T * Real.sqrt L ∧
      Normalized tube dom y z (η ∘ p) (fun n => (d (p n)).packet) :=
  incoming_data (Q := fun n => (d n).Q) (duration := fun n => (α+1)*T*(gain*η n))
    tube dom v₀ hψ hy plan.size plan.floor plan.ceiling plan.gain_pos hT he
    (fun n => (d n).source) (fun n => (d n).estimates D le_rfl)

end SingleControl.Signed
