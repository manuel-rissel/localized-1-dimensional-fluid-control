module

public import SingleControl.CollarPrefix
public import SingleControl.SignedGridLimit
public import SingleControl.CalibrationMeshLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Passing from a measured grid to its answer
-/

@[expose] public noncomputable section
namespace SingleControl.Signed
open SingleControl.CollarWave SingleControl.Cone.Rough Planar.ArcControl SingleControl.Separate
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1400000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α gain lo hi B B₁ J O R D : ℝ}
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



open MeasureTheory Pulse
variable {K₁ s T₀ a₀ a₁ μ C γ κ C₀ C₁ C₂ R₁ R₂ : ℝ}
    {l : VelocityInterpolation (interior A) K₁} {x : Solenoidal (interior A)}
    {drive : Reset.Drive (interior A) T₀} {z : Cone.Rough.BoundaryData c}
    {B₂ D₂ : Cone.Rough.V (interior A) T₀ →L[ℝ] Load (interior A) T₀}
    {err : Calibration.Wall L} {u' r : Lp ℝ 2 (time T₀)} {α₀ β : ℝ → ℝ}
    {M₀ : Scalar (interior A) →L[ℝ] H (interior A)}
    {X : ℕ → Solenoidal (interior A)} {J' : ℕ → Reset.Drive (interior A) T₀}
    {U' : ℕ → Lp ℝ 2 (time T₀)}
    {B' : ℕ → Cone.Rough.V (interior A) T₀ →L[ℝ] Load (interior A) T₀}
    {α' β' : ℕ → ℝ → ℝ} {k : ℕ → ℕ} {σ : ∀ n, Fin (k n) → Slot}
    {z₀ : ℕ → Scalar (interior A)}

theorem GridPlan.answer_mesh
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (g : ∀ n, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D (η n))
    (ans : Calibration.Answer tube dom l s x drive y z u' r B₂ D₂ err)
    (d : ∀ n, Calibration.Measured dom l s γ κ C₀ C₁ C₂ R₁ R₂ (η n) μ (σ n) (X n) (J' n)
      y v₀.Y₀ (U' n) (α' n) (β' n) (B' n) (g n).Q (g n).packet (z₀ n))
    (hs : 0 < s) (hT : s < T₀) (ha : 0 ≤ a₀) (hb : a₁ ≤ T₀)
    (hB : Calibration.Channel v₀.Y₀ α₀ u' B₂ C)
    (hr : ⇑r =ᵐ[time T₀] (Ioc a₀ a₁).indicator β)
    (hM : ∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (CollarWave.drift dom m α b₀ T gain x))
    (he : Transported D₂ (Calibration.window a₀ a₁ μ M₀ v₀.M))
    (hh : Tendsto η atTop (𝓝 0))
    (hn : ∀ n, a₀ + k n * η n = a₁)
    (ht : ∀ n i, (σ n i).stop ∈ Ioc (a₀+η n*i.val) (a₀+η n*i.val+η n))
    (hl : 0 ≤ R₁) (hl' : 0 ≤ R₂)
    (hi : Normalized tube dom z err η (fun n => (g n).packet))
    (hc : Continuous β) (hw : TendstoUniformlyOn β' β atTop (Icc a₀ a₁))
    (hx₀ : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J' atTop (𝓝 drive))
    (hu : Tendsto U' atTop (𝓝 u')) :
    Tendsto z₀ atTop (𝓝 ans.endValue) := by
  obtain ⟨H,_,hy⟩ := Calibration.profile_bound v₀.lift dom
  have hp : ∀ n, 0 < η n := fun n => (d n).cut.schedule.step
  have hh' : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall hp⟩
  refine Calibration.answer_mesh ans d hs hT ha hb hy hB hr hM ?_ he hh hn ht hl hl'
    (fun n => (g n).step) (fun n => (g n).moves) (plan.expansion hp hh g)
    (hi.prefix hh' hn ht hc hw) hx₀ hj hu
  intro w
  filter_upwards [v₀.field.acts w,v₀.represents] with x hx hz
  rw [hx,hz]

end SingleControl.Signed
