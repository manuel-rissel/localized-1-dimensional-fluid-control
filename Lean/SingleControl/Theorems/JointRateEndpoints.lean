module
public import SingleControl.Theorems.JointRatePhysical
public import SingleControl.Theorems.JointRateMesh
public import SingleControl.Theorems.JointRateBall
public import SingleControl.Theorems.JointLimitSignal

/-! # Applying the energy and delayed endpoint bounds to the actual round -/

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
  {H₀ : ℝ}

variable [CompactSpace K₃] [CompactSpace P]
  {y : ι → Cone.Rough.BoundaryData c} {G₀ : C(P,Signals c S)}
  {Z : C(K₃ × P,Scalar (interior Ω))}

variable {base : P → Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}

/-- The constant is fixed before choosing the physical angle, word pair
or mesh. The correction belongs to the same round as its terminal value. -/
theorem JointGridPlan.uniform_endpoints
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (ℓ : VelocityInterpolation (interior Ω) K₁)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S))
    (a₀ b₁ : ℝ) (ρ : Lp ℝ 2 (time S)) (hs₀ : 0 ≤ s) (hs : s < S)
    (hA : Cone.Background S S I₀ α₀) (hβ : ∀ i k, ∀ t ∈ Icc 0 S, |β₀ i k t| ≤ O)
    (hU : ∀ k, ⇑(U₀ k) =ᵐ[time S] α₀ k)
    (hR : ∀ k i, ⇑(Z₀ k i) =ᵐ[time S] β₀ i k)
    (hbase : ∀ k, Channel v₀.Y₀ (α₀ k) (U₀ k) (base k) H₀)
    (hg : ∀ k, G₀ k = scaled v₀.q (U₀ k) + sumTrace y (Z₀ k))
    (hi : ∀ k, JointWall.Idle s (α₀ k) (G₀ k))
    (hz : ∀ l k, JointWall.Reads dom v₀.Y₀ (X l) (F₀ l) (α₀ k) (G₀ k) (Z (l,k))) :
    ∃ C₀ ≥ 0, ∀ {T H₁ η ε : ℝ} {M₀ : Scalar (interior Ω) →L[ℝ] H (interior Ω)}
      {D₀ : P → Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S},
      T ∈ Icc (0:ℝ) 1 → gain*T ≤ 1 →
      (∀ k, Channel v₀.Y₀ (α₀ k + angleCost a₀ b₁ α gain b T • Clock.refund a₀)
        (U₀ k + angleCost a₀ b₁ α gain b T • ρ) (D₀ k) H₁) →
      (∀ w : Scalar (interior Ω), ⇑(M₀ w) =ᵐ[volume.restrict (interior Ω)]
        fun x => w x • vector (drift dom m α b₀ T gain x)) →
      ∀ z : SlotRound tube dom ℓ a₀ b₁ s (meanShift gain b T) X F₀ v₀.q y v₀.Y₀
        I.φ α₀ β₀ (fun k => U₀ k + angleCost a₀ b₁ α gain b T • ρ) Z₀ D₀ M₀ v₀.M η ε
        (correctionConstant gain M B₂ J r R * T * Real.sqrt L),
        ∀ v, ‖(z.solution v).endValue - Z v‖ ≤ C₀*(gain*T) := by
  refine (Clock.list_bound X F₀ hA hβ hU hR).elim ?_
  intro R₀ hR₀
  refine (list_uniform_compensated tube dom ℓ y v₀ m hs₀ hs
    a₀ b₁ α b₀ b ρ (correctionConstant gain M B₂ J r R) plan.gain_pos hR₀.1).elim ?_
  intro X₀ hx₀
  refine hx₀.2.elim ?_
  intro C₀ hc₀
  refine ⟨C₀,hc₀.1,?_⟩
  rintro T H₁ η ε M₀ D₀ hT hsize hD hM z ⟨l,k⟩
  have hd := hR₀.2 l k
  have h₁ := hi k
  have h₂ := hz l k
  rw [hg k] at h₁ h₂
  refine (hc₀.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 (hA.valid k).smooth.continuous hd.2.2.2.2
    (hbase k) h₁ h₂).elim ?_
  intro v hv
  refine hv.elim ?_
  intro W hW
  refine hW.elim ?_
  intro p₀ hq
  have hv' := hq.2 hT hsize z.size (hD k) z.transport hM (z.solution (l,k))
  rw [← hq.1]
  exact hv'.choose_spec.2.2.2.2

end SingleControl.SignedRealization
