module
public import SingleControl.Theorems.JointLimitTrial
public import SingleControl.Theorems.JointLimitMeasured
public import SingleControl.SignedRealizationClock
import Mathlib.Tactic.Linarith

/-! # Uniform cut of the realized train, with the full sum in every slot -/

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


open SingleControl.Mesh SingleControl.Pulse.Cartesian.SlotEnergy

namespace JointGridTrial
variable (g : JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
  gain r R B₂ J O W G T D h)
  {n : ℕ} {σ : Fin n → Slot} {d : Fin n → ι → ℝ}
  {Δ γ limit slope X₀ C : ℝ} {A₀ A₁ : ℝ → ℝ} {g₀ g₁ : Signals c S}

open SingleControl.Clock
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled SlotMeasured Channel)

variable {s ρ d₀ H₀ C₁ R₁ R₂ N₀ P : ℝ}
  {x : Solenoidal (interior Ω)} {F₀ : Reset.Drive (interior Ω) S}
  {ℓ : VelocityInterpolation (interior Ω) P} {β : ι → ℝ → ℝ}
  {z : Scalar (interior Ω)} {u₀ : Lp ℝ 2 (time S)}
  {op : Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}

theorem measured (tm : Timing S a₀ b₁ h ρ σ)
    (hB : 0 ≤ B₂) (hD : D ≤ C)
    (hen : MeshEnvelope dom f E δ (Fintype.card ι * Calibration.envelope B₂) T M (gain*h) C)
    (hr : ρ = T^6*(gain*h)) (ha : ∀ ℓ i, |listWeights σ β ℓ i| ≤ O)
    (hC : 0 ≤ C) (hc : C*h ≤ 1) (hw : ρ ≤ C*h) (hb : ρ*mass b ≤ C*h)
    (hv : Velocity S C (fun t => level S a₀ ρ d₀ σ A₀ t • v₀.Y₀))
    (hy : ∀ᵐ x ∂volume.restrict (interior Ω), ‖v₀.Y₀ x‖ ≤ C)
    (he : ∀ᵐ t ∂time S, g₁ t = g₀ t + addition b σ (g.slots (listWeights σ β)) t)
    (hf : ContDiff ℝ ∞ A₀) (hl : 0 ≤ limit)
    (hlim : ∀ t ∈ Icc 0 S, |level S a₀ ρ d₀ σ A₀ t| ≤ limit)
    (hvar : ∀ i, (∫ t in strip h σ i, |deriv (level S a₀ ρ d₀ σ A₀) t|) ≤ X₀)
    (hx : 1 ≤ X₀)
    (hg : ∀ᵐ t ∂time S, g₀ t = level S a₀ ρ d₀ σ A₀ t • v₀.q)
    (hs : SmoothLift (v₀.value dom) (v₀.diff dom) slope)
    (ht : Mesh.ReadsKicked dom v₀.Y₀ x F₀ (program S a₀ ρ d₀ σ b A₀) g₁ (ends σ) g.transport z)
    (hf' : (∫ t in Icc 0 S, ‖F₀ t‖^2) ≤ X₀)
    (hfit : Mesh.Fine dom (1/4) (sampleBudget dom v₀ limit slope C S X₀) C h)
    (ch : Channel v₀.Y₀ (level S a₀ ρ d₀ σ A₀) u₀ op H₀)
    (hbs : b₁ ≤ s) (hoff : ∀ t, s ≤ t → A₀ t = 0)
    (hAb : a₀ ≤ b₁) (hi : ‖x.val‖ ≤ N₀)
    (hF : ‖Cone.Rough.wallLoad dom 1 F₀ (scaled v₀.q u₀)‖ ≤ N₀)
    (hest : Estimates dom ℓ S (1/4) (sampleFactor (1/4) (sampleBudget dom v₀ limit slope C S X₀))
      C C₁ H₀ N₀ R₁ R₂ h) :
    Nonempty (SlotMeasured dom ℓ s (1/4) (sampleFactor (1/4) (sampleBudget dom v₀ limit slope C S X₀))
      C C₁ H₀ R₁ R₂ h (-(T^6*gain)*mass b) σ x F₀ v₀.q v₀.Y₀ u₀
      (level S a₀ ρ d₀ σ A₀) op g.transport (Mesh.packet σ g.transport (g.states σ (listWeights σ β))) z) := by
  have hr' : ∀ i, (σ i).r = T^6*(gain*h) := fun i => (tm.radius i).trans hr
  have mat := g.material (A₁ := program S a₀ ρ d₀ σ b A₀) hB hD hen hr' ha hC tm.packed tm.history hc
    (hr ▸ hw) (fun i => (tm.cost i).trans_le (mul_nonneg hC tm.step.le)) (hr ▸ hb)
    hv hy (fun _ => rfl) he
  have reg := g.regular mat hr' (fun i => tm.start.trans (tm.gap i)) tm.mono
    (level_smooth hf) hl hlim hvar hx hg hs
  have hop := (g.train hB hD hen hr' ha).1
  obtain ⟨J',hm,hp'⟩ := ch.physical
  have hres := Mesh.SlotRegular.read hop reg ht v₀.lift ℓ tm.time_pos tm.inside hm hp' hf'
    (by linarith) hfit
  rw [scaled_ident ch.value hg] at hres
  refine hres.elim fun q hq => ?_
  have hin : ‖q.U 0‖ ≤ N₀ := (congrArg norm hq.1.start).trans_le hi
  refine Calibration.measure_slots hq.1 hq.2 ch (tm.start.le.trans (hAb.trans hbs)) ?_
    (fun t h => level_off tm.start (hAb.trans hbs) h (hoff t h))
    (fun _ => rfl)
    (tm.drift_mass prep (by rw [hr,mul_assoc])) hest.small hest.le (hest.control q)
    (hest.energy q ch.bound hin hF)
  intro i
  exact (le_add_of_nonneg_right (half_pos tm.step).le).trans ((tm.span i).2.trans hbs)

end JointGridTrial
end SingleControl.SignedRealization
