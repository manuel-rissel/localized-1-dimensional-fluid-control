module
public import SingleControl.Theorems.CalibrationDrift
public import SingleControl.Theorems.CalibrationTraceRate
public import SingleControl.Theorems.CalibrationTerminal

/-! # The effective calibrated path solves the physical trace-dual equation -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {η : ℝ} {X₀ : H (interior A)}

/-- Identification for the same answer used in the two limits, with both
the window drift and the scalar error in the full physical spaces. -/
theorem Answer.physical (q : Answer tube dom l s x j y z u r B D e)
    (h : Channel Y α u B C) (hw : Transported D (window a b μ M N))
    (hM : ∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A),
      M v t = v t • (η • X₀ t))
    (hN : ∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A),
      N v t = v t • Y t) :
    Cone.Rough.Solution l 1 x.val (packetDrift a b η μ α Y X₀) j
      (packetTrace tube dom (scaled y u + scaled z r) e r) q.w q.W := by
  obtain ⟨J,hJ,hB⟩ := h.physical
  have hW := multiply_window (T := T) (a := a) (b := b) (μ := μ) hM hN
  refine ⟨packetTrace_input tube dom _ _ _,J + window a b μ M N,B+D,
    multiply_sum hJ hW,transport_sum hB hw,?_⟩
  exact Eq.mp (congrArg (fun F => Path l 1 x.val q.w (F + (B+D) q.w) q.W)
    (packetTrace_force tube dom j (scaled y u + scaled z r) e r).symm) q.combined

theorem target_physical {g : Signals c T} {z₀ : Scalar (interior A)}
    (h : Channel Y α u B C) (hi : JointWall.Idle s α g)
    (hz : JointWall.Reads dom Y x j α g z₀) (hs : 0 ≤ s)
    (l : VelocityInterpolation (interior A) K) :
    ∃ v W, Cone.Rough.Solution l 1 x.val (fun t => α t • Y) j (wallSignal dom c T g) v W ∧
      FinalBalance l s j v W ∧ Mesh.vorticity (interior A) W T = z₀ := by
  obtain ⟨J,hJ,hB⟩ := h.physical
  obtain ⟨_,_,v,W,hv,he⟩ := hz
  have a := JointWall.switch hv l
  have hm := Mesh.load_late dom hs j hJ hB (hi.mono fun _ h => h.1)
    (hi.mono fun _ h => h.2) v
  exact ⟨v,W,a,path_final (a.path hJ hB) hs hm,Mesh.vorticity_recovered dom he⟩

end SingleControl.Calibration
