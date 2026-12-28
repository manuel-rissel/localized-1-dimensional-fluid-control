module
public import SingleControl.Theorems.JointLimitSignals
public import SingleControl.Theorems.JointLimitTrain

/-! # Realization on the clock already used for the weak packet limit -/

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


open SingleControl.Mesh SingleControl.Pulse.Cartesian.SlotEnergy


open SingleControl.Clock

def listWeights {n : ℕ} (σ : Fin n → Slot) (β : ι → ℝ → ℝ) (l : Fin n) (i : ι) :=
  β i (σ l).stop

variable {η ε H : ℝ} {K₃ P : Type}
    [TopologicalSpace K₃] [CompactSpace K₃] [T2Space K₃]
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {A₀ : P → ℝ → ℝ} {β : P → ι → ℝ → ℝ} {I₀ : Set ℝ} {n : ℕ} {σ : Fin n → Slot}

theorem JointGridTrial.timed_trial
    (g : JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
      gain r R B₂ J O W G T D h)
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (hT : 0 < T) (tm : Timing S a₀ b₁ h ((T^6*gain)*h) σ)
    (ha : Cone.Background S S I₀ A₀)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β z.1 i z.2))
    (hb : ∀ k i, ∀ t ∈ Icc 0 S, |β k i t| ≤ O)
    (hH : 0 ≤ H) (hB : ∀ k t, t ∈ Icc 0 S → |A₀ k t| ≤ H)
    (hη : 0 < η) (hε : 0 < ε)
    (hs : 2*(netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b + n*(4*((T^6*gain)*h)^2)*H) < η/2)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S)) :
    let d := netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b
    ∃ (Z : C(K₃ × P,Scalar (interior Ω))) (G G₀ : C(P,Signals c S)),
      Calibration.Trial dom c v₀.Y₀ I.φ X F₀ A₀ Z η ε ∧
      (∀ k, ∀ᵐ t ∂time S, G₀ k t = Clock.level S a₀ ((T^6*gain)*h) d σ (A₀ k) t • v₀.q) ∧
      (∀ k, ∀ᵐ t ∂time S, G k t = G₀ k t +
        addition b σ (g.slots (listWeights σ (β k))) t) ∧
      (∀ l k, Mesh.ReadsKicked dom v₀.Y₀ (X l) (F₀ l)
        (Clock.program S a₀ ((T^6*gain)*h) d σ b (A₀ k)) (G k) (ends σ) g.transport (Z (l,k))) := by
  have hg := plan.gain_pos
  have hα := plan.height.1
  intro d
  refine tm.slot_trial (laws := fun k => g.slots (listWeights σ (β k)))
    (masks := fun k l => g.sources.combined (listWeights σ (β k) l))
    v₀.lift I.trace I.nonzero (fun _ _ => (g.sources.combined_smooth _).continuous.measurable)
    v₀.trace (fun _ _ => g.sources.wall_ae _) prep ha ?_ ?_ hH hB rfl
    (by positivity) (by positivity) hη hε hs ?_ X F₀
  · intro l
    unfold slots JointSources.wall
    exact continuous_finsetSum _ fun i _ =>
      ((hd i).comp (continuous_id.prodMk (continuous_const (y := (σ l).stop)))).smul
        continuous_const
  · intro k l x
    exact g.sources.combined_bound _ (fun i => hb k i _ (Ioo_subset_Icc_self (tm.inside l))) x
  rw [mul_assoc ((α+1)*T) gain h]
  exact g.applied.executes.kick

end SingleControl.SignedRealization
