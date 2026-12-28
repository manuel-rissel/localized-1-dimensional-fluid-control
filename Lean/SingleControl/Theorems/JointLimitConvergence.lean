module
public import SingleControl.Theorems.JointLimitSubsequence
public import SingleControl.Theorems.JointLimitMesh

/-! # Strong terminal convergence from the simultaneous transported samples -/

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
variable {K₁ s μ C' γ κ C₀ C₁ C₂ R₁ R₂ : ℝ}
    {ℓ : VelocityInterpolation (interior Ω) K₁} {x : Solenoidal (interior Ω)}
    {drive : Reset.Drive (interior Ω) S}
    {B' D' : Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}
    {u' : Lp ℝ 2 (time S)} {r' : ι → Lp ℝ 2 (time S)} {α₀ : ℝ → ℝ} {β : ι → ℝ → ℝ}
    {M₀ : Scalar (interior Ω) →L[ℝ] H (interior Ω)}
    {X : ℕ → Solenoidal (interior Ω)} {J' : ℕ → Reset.Drive (interior Ω) S}
    {U' : ℕ → Lp ℝ 2 (time S)}
    {B₁' : ℕ → Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}
    {α' : ℕ → ℝ → ℝ} {β' : ι → ℕ → ℝ → ℝ} {z₀ : ℕ → Scalar (interior Ω)}

theorem measure_limit
    (ans : Calibration.SlotAnswer tube dom ℓ s x drive v₀.q C.limit.y u' r' B' D' C.limit.e)
    (d : ∀ n, Calibration.SlotMeasured dom ℓ s γ κ C₀ C₁ C₂ R₁ R₂ (C.η n) μ (C.slot n)
      (X n) (J' n) v₀.q v₀.Y₀ (U' n) (α' n) (B₁' n) (C.trial n).transport
      (fun l => C.sent n l (fun i => β' i n (C.stamp n l))) (z₀ n))
    (hs : 0 < s) (hT : s < S) (ha : 0 ≤ a₀) (hb : b₁ ≤ S)
    (hB : Calibration.Channel v₀.Y₀ α₀ u' B' C')
    (hr : ∀ i, ⇑(r' i) =ᵐ[time S] (Ioc a₀ b₁).indicator (β i))
    (hM : ∀ w : Scalar (interior Ω), ⇑(M₀ w) =ᵐ[volume.restrict (interior Ω)]
      fun x => w x • vector (drift dom m α b₀ T gain x))
    (he : Transported D' (Calibration.window a₀ b₁ μ M₀ v₀.M))
    (hl : 0 ≤ R₁) (hl' : 0 ≤ R₂)
    (hc : ∀ i, Continuous (β i)) (hw : ∀ i, TendstoUniformlyOn (β' i) (β i) atTop (Icc a₀ b₁))
    (hx₀ : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J' atTop (𝓝 drive))
    (hu : Tendsto U' atTop (𝓝 u')) :
    Tendsto z₀ atTop (𝓝 ans.endValue) := by
  obtain ⟨H,_,hy⟩ := Calibration.profile_bound v₀.lift dom
  refine Calibration.slot_mesh ans d hs hT ha hb hy hB hr hM ?_ he
    (tendsto_nhdsWithin_iff.mp C.limit.mesh).1
    (fun n => by rw [(C.timed n).width,add_sub_cancel]) (fun n => (C.timed n).cell) hl hl'
    (fun n => (C.trial n).applied.executes.step) (fun n => (C.trial n).applied.executes.acts)
    C.expansion (C.incoming hc hw) hx₀ hj hu
  intro w
  filter_upwards [v₀.field.acts w,v₀.represents] with x hx hz
  rw [hx,hz]

end JointClock
end SingleControl.SignedRealization
