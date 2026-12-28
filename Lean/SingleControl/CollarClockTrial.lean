module

public import SingleControl.CollarClockData
public import SingleControl.SignedBoundary
public import SingleControl.SignedGridLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The physical kicked trial at the chosen calibrated mesh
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
    {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}



open MeasureTheory Pulse SingleControl.Clock
variable {S a₀ b₁ η ε H : ℝ} {K₃ P : Type}
    [TopologicalSpace K₃] [CompactSpace K₃] [T2Space K₃]
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {A₀ β : P → ℝ → ℝ} {I₀ : Set ℝ} {n : ℕ} {σ : Fin n → Slot}

theorem GridTrial.timed_trial
    (g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h)
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hT : 0 < T) (tm : Timing S a₀ b₁ h ((T^6*gain)*h) σ)
    (ha : Cone.Background S S I₀ A₀)
    (hd : Continuous (fun z : P × ℝ => β z.1 z.2))
    (hb : ∀ k, ∀ t ∈ Icc 0 S, |β k t| ≤ O)
    (hH : 0 ≤ H) (hB : ∀ k t, t ∈ Icc 0 S → |A₀ k t| ≤ H)
    (hη : 0 < η) (hε : 0 < ε)
    (hs : 2*(netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b + n*(4*((T^6*gain)*h)^2)*H) < η/2)
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S)) :
    let d := netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b
    ∃ (Z : C(K₃ × P,Scalar (interior A))) (G G₀ : C(P,Signals c S)),
      Calibration.Trial dom c v₀.Y₀ p.u X F₀ A₀ Z η ε ∧
      (∀ k, ∀ᵐ t ∂time S, G₀ k t = Clock.level S a₀ ((T^6*gain)*h) d σ (A₀ k) t • v₀.q) ∧
      (∀ k, ∀ᵐ t ∂time S, G k t = G₀ k t + extra b σ (weights σ (β k)) t • g.source.setup.q) ∧
      (∀ l k, Mesh.ReadsKicked dom v₀.Y₀ (X l) (F₀ l)
        (Clock.program S a₀ ((T^6*gain)*h) d σ b (A₀ k)) (G k) (ends σ) g.Q (Z (l,k))) := by
  have hg := plan.gain_pos
  have hα := plan.height.1
  intro d
  refine tm.trial v₀.lift (Inlet.inlet_trace p) (nonzero p) g.source.smooth.continuous.measurable
    v₀.trace g.source.setup.trace prep ha hd ?_ hH hB rfl (by positivity) (by positivity)
    hη hε hs ?_ X F₀
  · intro k i x
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hb k _ (Ioo_subset_Icc_self (tm.inside i)))
      (abs_nonneg _)).trans (g.source.bound _)
  rw [mul_assoc ((α+1)*T) gain h]
  exact g.applied.executes.kick

end SingleControl.Signed
