module
public import SingleControl.Theorems.JointLimitRound

/-! # The limit for a fixed angle starts from the chosen physical clock -/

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
variable [CompactSpace K₃] [T2Space K₃] [CompactSpace P] [T2Space P]
  {refund : Lp ℝ 2 (time S)} {y : ι → Cone.Rough.BoundaryData c}

include C in
theorem round
    (ℓ : VelocityInterpolation (interior Ω) K₁)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S))
    (hD : 0 ≤ D) (hT : 0 < T) (hη : 0 < η) (hε : 0 < ε)
    (ha : 0 < a₀) (hab : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hA : Cone.Background S S I₀ α₀) (hsup : I₀ ⊆ Ioo a₀ b₁)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (hβ : ∀ i k, ∀ t ∈ Icc 0 S, |β₀ i k t| ≤ O)
    (hU : ∀ k, ⇑(U₀ k) =ᵐ[time S] α₀ k)
    (hr : ⇑refund =ᵐ[time S] Clock.refund a₀)
    (hR : ∀ k i, ⇑(Z₀ k i) =ᵐ[time S] (Ioc a₀ b₁).indicator (β₀ i k))
    (hy : ∀ i, ⇑(y i) =ᵐ[Cone.Inlet.ds c] copies dom B F j u (Ψ i))
    (hsmall : 2*angleCost a₀ b₁ α gain b T < η/2)
    (hB : ∀ k, Channel v₀.Y₀ (α₀ k + angleCost a₀ b₁ α gain b T • Clock.refund a₀)
      (U₀ k + angleCost a₀ b₁ α gain b T • refund) (D₀ k) H)
    (hM : ∀ w : Scalar (interior Ω), ⇑(M₀ w) =ᵐ[volume.restrict (interior Ω)]
      fun x => w x • vector (drift dom m α b₀ T gain x)) :
    Nonempty (SlotRound tube dom ℓ a₀ b₁ s (meanShift gain b T) X F₀ v₀.q y v₀.Y₀
      I.φ α₀ β₀ (fun k => U₀ k + angleCost a₀ b₁ α gain b T • refund) Z₀ D₀ M₀ v₀.M η ε
      (correctionConstant gain M B₂ J r R * T * Real.sqrt L)) := by
  let d := angleCost a₀ b₁ α gain b T
  have hoff (k : P) (t : ℝ) (ht : s ≤ t) : α₀ k t = 0 :=
    image_eq_zero_of_notMem_tsupport fun hv =>
      (hb.le.trans ht).not_gt (hsup (hA.common k hv)).2
  obtain ⟨p,hp,⟨z⟩⟩ := C.runs ℓ X F₀ hD hT hη hε ha hab hb hs hA hd hβ hoff
    (fun k => shift_ae (hU k) hr d) hsmall
  have hv : Varies α₀ U₀ := fun u v hu => full_limit (hU v) (fun n => hU (u n)) hu
  have he : y = C.limit.y := funext fun i =>
    Lp.ext ((hy i).trans (C.limit.inlet i).symm)
  rw [he]
  exact z.round ha hab hb hs (shifted_varies hv refund d) hB
    (fun k => shift_off ha hab hb ((hA.common k).trans hsup) d)
    (fun i k => (hd i).comp (continuous_const.prodMk continuous_id)) hR hM

end JointClock
end SingleControl.SignedRealization
