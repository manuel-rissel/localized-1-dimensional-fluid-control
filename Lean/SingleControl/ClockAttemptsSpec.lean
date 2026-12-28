module
public import SingleControl.ClockTrial
public import SingleControl.CalibrationAttempt
public import SingleControl.SignedGridSequence
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Cone.Passive SingleControl.CollarWave
open SingleControl.WavePacket.Word SingleControl.Signed SingleControl.Separate

def Attempts : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c}
    {L δ t u τ T M N α gain lo hi B J O R D : ℝ}
    {K U I : Set ℝ} {b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
    {B₀ : Inlet.Band p t} {j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}
    {S a₀ b₁ s K₁ η ε : ℝ} (l₀ : VelocityInterpolation (interior A) K₁)
    {K₃ P : Type} [TopologicalSpace K₃] [CompactSpace K₃] [T2Space K₃]
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S))
    {α₀ β₀ : P → ℝ → ℝ} {I₀ : Set ℝ} {U₀ : P → Lp ℝ 2 (time S)}
    (W G : List (Leg q.levels)),
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O →
    0 ≤ D → 0 < T → 0 < η → 0 < ε → 0 < a₀ → a₀ < b₁ → b₁ < s → s < S →
    Cone.Background S S I₀ α₀ → Continuous (fun z : P × ℝ => β₀ z.1 z.2) →
    1 ≤ O → (∀ k, ∀ t ∈ Icc 0 S, |β₀ k t| ≤ O) → (∀ k t, s ≤ t → α₀ k t = 0) →
    (∀ k, ⇑(U₀ k) =ᵐ[time S]
      α₀ k + netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b • refund a₀) →
    2*netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b < η/2 →
    ∃ (κ C₀ C₁ C₂ R₁ R₂ : ℝ) (err : ℝ → ℝ),
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ →
      ∀ g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h,
      ∃ σ : Fin n → Pulse.Slot, Timing S a₀ b₁ h ((T^6*gain)*h) σ ∧
        Nonempty (Calibration.Attempt dom l₀ s (1/4) κ C₀ C₁ C₂ R₁ R₂ h (-(T^6*gain)*Pulse.mass b)
          σ X F₀ v₀.q v₀.Y₀ p.u α₀ β₀ U₀ g.Q g.packet η ε (err h))

end SingleControl.Clock
