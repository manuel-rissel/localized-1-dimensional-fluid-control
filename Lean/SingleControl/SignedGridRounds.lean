module
public import SingleControl.SignedCompactGrid
public import SingleControl.SignedClocked
public import SingleControl.CalibrationRoundExists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Physical trials and their common limit at every sufficiently small angle -/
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
    {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}

variable {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  [CompactSpace K₃] [T2Space K₃] [CompactSpace P] [T2Space P]
  {S K₁ s a₀ b₁ η ε : ℝ}
  {l₀ : VelocityInterpolation (interior A) K₁}
  {X : C(K₃,Solenoidal (interior A))} {F₀ : C(K₃,Reset.Drive (interior A) S)}
  {α₀ α₁ β₀ : P → ℝ → ℝ} {I₀ : Set ℝ}
  {G₀ : C(P,Signals c S)} {Z : C(K₃ × P,Scalar (interior A))}
  {U₀ R₀ : P → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior A) →L[ℝ] H (interior A)}
  {D₀ : P → Cone.Rough.V (interior A) S →L[ℝ] Load (interior A) S}
  {C : ℝ}


theorem GridPlan.rounds
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (l₀ : VelocityInterpolation (interior A) K₁)
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S))
    (G₀ : C(P,Signals c S)) (Z : C(K₃ × P,Scalar (interior A)))
    (hη : 0 < η) (hε : 0 < ε)
    (ha : 0 < a₀) (h₀ : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hA : Cone.Background S S I₀ α₀) (hD : Continuous (fun z : P × ℝ => β₀ z.1 z.2))
    (hO : 1 ≤ O) (hbound : ∀ k, ∀ t ∈ Icc 0 S, |β₀ k t| ≤ O)
    (hα : ∀ k t, s ≤ t → α₀ k t = 0)
    (hR : ∀ k, ⇑(R₀ k) =ᵐ[time S] (Ioc a₀ b₁).indicator (β₀ k)) :
    ∀ᶠ T : ℝ in 𝓝[>] 0,
    ∀ {U₀ : P → Lp ℝ 2 (time S)}
      {D₀ : P → Cone.Rough.V (interior A) S →L[ℝ] Load (interior A) S}
      {M₀ : Scalar (interior A) →L[ℝ] H (interior A)} {C : ℝ},
    Calibration.Varies α₀ U₀ →
    (∀ k, Calibration.Channel v₀.Y₀
      (α₀ k + Clock.netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b • Clock.refund a₀)
      (U₀ k) (D₀ k) C) →
    (∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (CollarWave.drift dom m α b₀ T gain x)) →
    Nonempty (Calibration.Round tube dom l₀ a₀ b₁ s (-(T^6*gain)*Pulse.mass b) X F₀
      v₀.q y v₀.Y₀ p.u α₀ β₀ U₀ R₀ G₀ Z D₀ M₀ v₀.M η ε
      (Calibration.correctionConstant gain M B J lo hi * T * Real.sqrt L)) := by
  have hcost := ((grid_cost a₀ b₁ α gain b).const_mul 2).eventually
    (gt_mem_nhds (show 2*(0:ℝ) < η/2 by linarith))
  filter_upwards [plan.cells,hcost,self_mem_nhdsWithin] with T ht hsmall hT
  obtain ⟨W,G,D,hD₀,hcells⟩ := ht
  intro U₀ D₀ M₀ C hU hc hM
  obtain ⟨κ,C₀,C₁,C₂,R₁,R₂,err,hl,hr,he,hp⟩ := Clock.attempts l₀ X F₀ W G plan hD₀
    hT hη hε ha h₀ hb hs hA hD hO hbound hα (fun k => (hc k).value) hsmall
  have hβ (k : P) : Continuous (β₀ k) := hD.comp (continuous_const.prodMk continuous_id)
  refine Calibration.round_exists plan hψ hy hT ha h₀ hb hs hU hc ?_ hβ hR hM hcells hl hr he hp
  intro k t ht
  rw [Pi.add_apply,Pi.smul_apply,hα k t ht,(Clock.refund_null ha
    (h₀.le.trans (hb.le.trans ht))).eq_of_nhds]
  simp

end SingleControl.Signed
