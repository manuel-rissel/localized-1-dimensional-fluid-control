module
public import SingleControl.MeshMatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Construct the calibrated cut from the actual sampled evolution -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

variable (m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
  (op : PassageBounds dom Q σ D₁ h C)

include m op in
theorem Material.read
    (hr : ReadsKicked dom Y x f α g (ends σ) Q q)
    (hY : ProfileLift p Y) (l : VelocityInterpolation (interior E) R)
    (hc : Continuous α) (hT : 0 < T)
    (ht : StrictMono (ends σ)) (hi : ∀ i, ends σ i ∈ Ioo 0 T)
    (hn : Multiplies T (fun t => A₀ t • Y) N) (hp : Transported P N)
    (hs : ∀ r U, (∀ i, Before dom Y 0 x f α g Q (ends σ) r U i) →
      ∃ S, Sampled σ D₁ U r S γ h κ) :
    ∃ d : Calibration.Cut dom T Δ γ h κ C σ l (wallLoad dom 1 f g₀) P,
      Matches d x q Y A₀ Q b₂ D₁ := by
  obtain ⟨_,_,hy⟩ := hY.velocity dom hc T
  obtain ⟨M,hm⟩ := hy.spatial
  unfold ReadsKicked at hr
  refine (integrate (dom := dom) (p := p) (Y := Y)
    (T := T) (a := 0) (τ := ends σ) (x := x) (f := f) (g := g) (α := α) (q := q) (Q := Q)
    hY l hm hc le_rfl hT ht hi hr).elim fun r hr => ?_
  refine hr.elim fun u hu => ?_
  refine hu.elim fun U hU => ?_
  have hl := hU.1.raw ht hi
  obtain ⟨S,hS⟩ := hs r U hU.2
  exact ⟨m.cut op hl hU.2 hm hn hp hS,hU.1.start,hU.1.finish,rfl,rfl,rfl,rfl,rfl,rfl,hn⟩

end SingleControl.Mesh
