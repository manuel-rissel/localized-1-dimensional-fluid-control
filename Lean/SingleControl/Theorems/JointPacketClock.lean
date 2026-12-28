module
public import SingleControl.Theorems.JointPacketSequence
public import SingleControl.ClockSpacing

/-! # Products, physical slot samples and moments on the common clock -/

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
variable [Live I B j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}
variable (C : JointClock plan W G T D S a₀ b₁)
    {β : ι → ℝ → ℝ} {β' : ι → ℕ → ℝ → ℝ}

namespace JointClock


def stamp (n : ℕ) (l : Fin (C.k n)) := (C.slot n l).stop

theorem span (n : ℕ) (l : Fin (C.k n)) : C.stamp n l ∈ Icc a₀ b₁ := by
  have h := (C.timed n).span l
  unfold stamp
  constructor <;> linarith [h.1,h.2,(C.timed n).step]

theorem width : ∀ᶠ n in atTop, a₀ + C.k n * C.η n = b₁ :=
  Eventually.of_forall fun n => by rw [(C.timed n).width,add_sub_cancel]

theorem cells : ∀ᶠ n in atTop, ∀ l, C.stamp n l ∈
    Ioc (a₀+C.η n*l.val) (a₀+C.η n*l.val+C.η n) :=
  Eventually.of_forall fun n => (C.timed n).cell

theorem uniform_steps (hc : ∀ i, Continuous (β i))
    (hu : ∀ i, TendstoUniformlyOn (β' i) (β i) atTop (Icc a₀ b₁)) (i : ι) :
    TendstoUniformlyOn
      (fun n => Calibration.heldCoefficient a₀ (C.η n) (C.stamp n) (β' i n))
      (β i) atTop (Ioc a₀ b₁) :=
  Calibration.heldCoefficient_uniform C.limit.mesh C.width C.cells (hc i) (hu i)

theorem weak_product (hc : ∀ i, Continuous (β i))
    (hu : ∀ i, TendstoUniformlyOn (β' i) (β i) atTop (Icc a₀ b₁))
    (v : Calibration.WallSpaceTime (volume.restrict (Ioc a₀ b₁)) L) :
    Tendsto (fun n => ⟪C.limit.step a₀ b₁ n (C.stamp n) (fun i => β' i n),v⟫_ℝ) atTop
      (𝓝 ⟪C.limit.target a₀ b₁ hc,v⟫_ℝ) :=
  C.limit.weak_product C.width C.cells hc hu v

/-- The exact value in each time cell uses the error of that same
transported grid, with a common stamp for the finite list. -/
theorem cell_value (n : ℕ) (l : Fin (C.k n)) (β : ι → ℝ → ℝ) :
    ∀ᵐ v ∂(volume.restrict (Ioc a₀ b₁)).prod (volume.restrict (Ico (0:ℝ) L)),
      v.1 ∈ Ioc (a₀+C.η n*l.val) (a₀+C.η n*l.val+C.η n) →
      C.limit.step a₀ b₁ n (C.stamp n) β v =
        ∑ i, β i (C.stamp n l) *
          (testTrace f v₀.θ dom B F j u (Ψ i) v.2 + C.limit.w i n v.2) := by
  filter_upwards [C.limit.step_ae a₀ b₁ n (C.stamp n) β] with v hv
  intro ht
  rw [hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Calibration.heldCoefficient_value (C.timed n).step _ _ l ht]
  rfl

def sent (n : ℕ) (l : Fin (C.k n)) (d : ι → ℝ) :=
  (C.trial n).transport ((C.trial n).sources.state (C.slot n l) d (C.stamp n l))

theorem sample (n : ℕ) (l : Fin (C.k n)) (d : ι → ℝ) :
    C.sent n l d = ∑ i, d i • (C.trial n).packet i :=
  (C.trial n).sample (C.slot n l) d

theorem incoming (hc : ∀ i, Continuous (β i))
    (hu : ∀ i, TendstoUniformlyOn (β' i) (β i) atTop (Icc a₀ b₁))
    (v : Scalar (interior Ω)) (t : ℝ) :
    Tendsto (fun n => ∑ l, if C.stamp n l ≤ t then
      ⟪recover dom (C.sent n l (fun i => β' i n (C.stamp n l))),recover dom v⟫_ℝ else 0) atTop
      (𝓝 (∫ t' in Ioc a₀ b₁ ∩ Iic t,
        ∑ i, β i t' * (functional dom (C.limit.y i) v +
          Calibration.wallLoad tube dom (C.limit.e i) v))) := by
  simp only [C.sample]
  exact C.limit.packet_prefix C.width C.cells hc hu v t

theorem moment {ξ : Plane → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hw : ∀ x ∈ frontier Ω, ξ x = 0) :
    ∃ C₀ ≥ 0, ∀ n (l : Fin (C.k n)) (d : ι → ℝ),
      |(∫ x in interior Ω, ξ x * C.sent n l d x) +
        C.η n * (∫ s in Ico (0:ℝ) L, f.normal ξ s *
          (∑ i, d i • (C.limit.Ψ i + C.limit.w i n)) s)| ≤
        (∑ i, |d i|) * (C₀ * C.η n ^ 2) := by
  obtain ⟨C₀,hC₀,h⟩ := Calibration.joint_moment tube dom hξ hw M J
    plan.size plan.floor plan.ceiling plan.gain_pos
  refine ⟨C₀,hC₀,fun n l d => ?_⟩
  rw [C.sample]
  exact h (fun i => C.limit.packet i n) C.limit.profile d

theorem error_bound (n : ℕ) (d : ι → ℝ) :
    (∑ i, d i • C.limit.w i n) ∈ Calibration.essentialBall L
      ((∑ i, |d i|) * (Calibration.correctionConstant gain M B₂ J r R * T)) :=
  Calibration.essentialBall_weighted (fun i => (C.limit.packet i n).essential) d

theorem limit_bound (d : ι → ℝ) :
    (∑ i, d i • C.limit.e i) ∈ Calibration.essentialBall L
      ((∑ i, |d i|) * (Calibration.correctionConstant gain M B₂ J r R * T)) :=
  Calibration.essentialBall_weighted C.limit.bound d

end JointClock
end SingleControl.SignedRealization
