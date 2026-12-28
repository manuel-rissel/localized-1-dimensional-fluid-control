module
public import SingleControl.Theorems.JointLimitAttempts
public import SingleControl.Theorems.JointPacketFamily

/-! # Restricting a joint clock without changing its weak limits -/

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
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U] {W G : List (Leg q.levels)}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}


variable (C : JointClock plan W G T D S a₀ b₁)

namespace JointClock

/-- Every transport, slot and correction is retained on the subsequence. -/
def subseq {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) : JointClock plan W G T D S a₀ b₁ where
  k := C.k ∘ p
  η := C.η ∘ p
  trial n := C.trial (p n)
  slot n := C.slot (p n)
  timed n := C.timed (p n)
  limit := {
    y := C.limit.y
    Ψ := C.limit.Ψ
    w := fun i => C.limit.w i ∘ p
    e := C.limit.e
    mesh := C.limit.mesh.comp hp
    inlet := C.limit.inlet
    profile := C.limit.profile
    packet := fun i n => C.limit.packet i (p n)
    bound := C.limit.bound
    norm := C.limit.norm
    weak := fun i v => (C.limit.weak i v).comp hp
    recovered := fun i v => (C.limit.recovered i v).comp hp }

theorem expansion :
    Calibration.Expansion Ω C.η
      (fun n => twoSurvivors dom m (W.map (q.run e a band (gain*C.η n)))
        (G.map (q.run e a band (gain*C.η n))) α b₀ T (gain*C.η n))
      (fun n => delivery dom m (W.map (q.run e a band (gain*C.η n)))
        (G.map (q.run e a band (gain*C.η n))) α b₀ T (gain*C.η n))
      (drift dom m α b₀ T gain) :=
  applied_expansion (w := q.wall e a) (W := W) (G := G) tube band plan.gain_pos
    (fun n => (C.timed n).step) (tendsto_nhdsWithin_iff.mp C.limit.mesh).1
    (fun n => (C.trial n).applied)

end JointClock
end SingleControl.SignedRealization
