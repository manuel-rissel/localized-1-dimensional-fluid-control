module
public import SingleControl.Theorems.JointLimitConvergence
public import SingleControl.SignedRealizationCompact

/-! # Realized common meshes and their measured nonlinear cuts -/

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



open SingleControl.Calibration

variable {s K₁ η ε : ℝ} {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  {ℓ : VelocityInterpolation (interior Ω) K₁}
  {X : C(K₃,Solenoidal (interior Ω))} {F₀ : C(K₃,Reset.Drive (interior Ω) S)}
  {α₀ α₁ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {I₀ : Set ℝ}
  {U₀ : P → Lp ℝ 2 (time S)} {Z₀ : P → ι → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior Ω) →L[ℝ] H (interior Ω)}
  {D₀ : P → Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}
  {H : ℝ}

namespace JointClock
variable (C : JointClock plan W G T D S a₀ b₁)

/-- Each recorded trajectory keeps its physical realization and the
measurements of the transported samples from exactly this clock. -/
structure Runs (C : JointClock plan W G T D S a₀ b₁)
    (ℓ : VelocityInterpolation (interior Ω) K₁) (s : ℝ)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S))
    (α₀ : P → ℝ → ℝ) (β₀ : ι → P → ℝ → ℝ) (U₀ : P → Lp ℝ 2 (time S)) (η ε : ℝ) where
  κ : ℝ
  C₀ : ℝ
  C₁ : ℝ
  C₂ : ℝ
  R₁ : ℝ
  R₂ : ℝ
  err : ℝ → ℝ
  first : 0 ≤ R₁
  second : 0 ≤ R₂
  small : Tendsto err (𝓝[>] 0) (𝓝 0)
  run : ∀ n, SlotAttempt dom ℓ s (1/4) κ C₀ C₁ C₂ R₁ R₂ (C.η n) (meanShift gain b T)
    (C.slot n) X F₀ v₀.q v₀.Y₀ I.φ α₀ U₀ (C.trial n).transport
    (fun k l => C.sent n l (C.amplitudes β₀ n l k)) η ε (err (C.η n))

theorem runs [CompactSpace K₃] [T2Space K₃] [CompactSpace P] [T2Space P]
    (ℓ : VelocityInterpolation (interior Ω) K₁)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S))
    (hD : 0 ≤ D) (hT : 0 < T) (hη : 0 < η) (hε : 0 < ε)
    (ha : 0 < a₀) (hab : a₀ < b₁) (hbs : b₁ < s) (hs : s < S)
    (hA : Cone.Background S S I₀ α₀)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (hβ : ∀ i k, ∀ t ∈ Icc 0 S, |β₀ i k t| ≤ O)
    (hoff : ∀ k t, s ≤ t → α₀ k t = 0)
    (hU : ∀ k, ⇑(U₀ k) =ᵐ[time S] α₀ k + angleCost a₀ b₁ α gain b T • Clock.refund a₀)
    (hsmall : 2*angleCost a₀ b₁ α gain b T < η/2) :
    ∃ p : ℕ → ℕ, ∃ hp : StrictMono p,
      Nonempty (Runs (C.subseq hp.tendsto_atTop) ℓ s X F₀ α₀ β₀ U₀ η ε) := by
  obtain ⟨κ,C₀,C₁,C₂,R₁,R₂,err,h₁,h₂,he,hp⟩ :=
    plan.attempts_on ℓ X F₀ W G hD hT hη hε ha hab hbs hs hA hd hβ hoff hU hsmall
  obtain ⟨n₀,h⟩ := eventually_atTop.1 (C.limit.mesh.eventually hp)
  refine ⟨fun n => n₀+n,strictMono_id.const_add _,⟨κ,C₀,C₁,C₂,R₁,R₂,err,h₁,h₂,he,?_⟩⟩
  intro n
  let i := n₀+n
  have ht := C.timed i
  rw [← mul_assoc] at ht
  exact Classical.choice (h i (Nat.le_add_right _ _) _ (C.timed i).width (C.trial i) _ ht)

end JointClock
end SingleControl.SignedRealization
