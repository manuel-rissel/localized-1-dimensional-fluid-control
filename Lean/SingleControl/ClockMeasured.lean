module
public import SingleControl.ClockDrive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Measuring the exact compensated trajectories -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 1800000



open Planar.ArcControl SingleControl.JointWall SingleControl.Signed
open SingleControl.Cone.Passive
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq Measured Channel Attempt)
variable {T a b s θ h ρ d κ R M C H₀ C₁ R₁ R₂ N P X₀ slope limit Δ η ε err : ℝ}
  {Γ A E : Set Plane} {dom : Domain (interior A) Γ} {c : Arcs (interior A) Γ}
  {p : Densities c} {L δ gain lo hi τ r B K O : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
  {I : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {ψ w α β : ℝ → ℝ} {prep : Calibration.Preparation w}
  {n : ℕ} {σ : Fin n → Pulse.Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {g g₀ : Signals c T} {l : VelocityInterpolation (interior A) P}
  {z : Scalar (interior A)} {u : Lp ℝ 2 (time T)}
  {op : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

variable (src : TiledSource tube dom v₀ prep J I Z τ θ (gain*h) M gain lo hi B K O ψ)
variable (m : Timing T a b h ρ σ)
include m

theorem Timing.measured
    (hp : PacketPassage dom c p v₀.Y₀ f E δ B θ (gain*h) h C Δ Q)
    (hr : ρ = θ^6*(gain*h)) (ha : ∀ i, |weights σ β i| ≤ O)
    (hC : 0 ≤ C) (hc : C*h ≤ 1) (hw : ρ ≤ C*h) (hb : ρ*mass w ≤ C*h)
    (hv : Velocity T C (fun t => level T a ρ d σ α t • v₀.Y₀))
    (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖v₀.Y₀ x‖ ≤ C)
    (he : ∀ᵐ t ∂time T, g t = g₀ t + extra w σ (weights σ β) t • src.setup.q)
    (hf : ContDiff ℝ ∞ α) (hl : 0 ≤ limit)
    (hlim : ∀ t ∈ Icc 0 T, |level T a ρ d σ α t| ≤ limit)
    (hvar : ∀ i, (∫ t in strip h σ i, |deriv (level T a ρ d σ α) t|) ≤ X₀)
    (hx : 1 ≤ X₀)
    (hg : ∀ᵐ t ∂time T, g₀ t = level T a ρ d σ α t • v₀.q)
    (hs : SmoothLift (v₀.value dom) (v₀.diff dom) slope)
    (ht : Mesh.ReadsKicked dom v₀.Y₀ x j (program T a ρ d σ w α) g (ends σ) Q z)
    (hf' : (∫ t in Icc 0 T, ‖j t‖^2) ≤ X₀)
    (hfit : Mesh.Fine dom (1/4) (sampleBudget dom v₀ limit slope C T X₀) C h)
    (ch : Channel v₀.Y₀ (level T a ρ d σ α) u op H₀)
    (hbs : b ≤ s) (hoff : ∀ t, s ≤ t → α t = 0)
    (hAb : a ≤ b) (hi : ‖x.val‖ ≤ N)
    (hF : ‖Cone.Rough.wallLoad dom 1 j (scaled v₀.q u)‖ ≤ N)
    (hest : Estimates dom l T (1/4) (sampleFactor (1/4) (sampleBudget dom v₀ limit slope C T X₀))
      C C₁ H₀ N R₁ R₂ h) :
    Nonempty (Measured dom l s (1/4) (sampleFactor (1/4) (sampleBudget dom v₀ limit slope C T X₀))
      C C₁ H₀ R₁ R₂ h (-(θ^6*gain)*mass w) σ x j v₀.q v₀.Y₀ u
      (level T a ρ d σ α) β op Q (Q src.unit) z) := by
  have hr' : ∀ i, (σ i).r = θ^6*(gain*h) := fun i => (m.radius i).trans hr
  have mat := src.material (α := program T a ρ d σ w α) hp hr' ha hC m.packed m.history hc
    (hr ▸ hw) (fun i => (m.cost i).trans_le (mul_nonneg hC m.step.le)) (hr ▸ hb)
    hv hy (fun _ => rfl) he
  have reg := src.regular mat hr' (fun i => m.start.trans (m.gap i)) m.mono
    (level_smooth hf) hl hlim hvar hx hg hs
  have hop := (src.train hp hr' ha).1
  obtain ⟨J',hm,hp'⟩ := ch.physical
  have hres := Mesh.Regular.read hop reg ht v₀.lift l m.time_pos m.inside hm hp' hf'
    (by linarith) hfit
  rw [scaled_ident ch.value hg] at hres
  refine hres.elim fun q hq => ?_
  have hin : ‖q.U 0‖ ≤ N := (congrArg norm hq.1.start).trans_le hi
  refine Calibration.measure_cut hq.1 hq.2 ch (m.start.le.trans (hAb.trans hbs)) ?_
    (fun t h => level_off m.start (hAb.trans hbs) h (hoff t h))
    (src.incoming σ (weights σ β) Q)
    (m.drift_mass prep (by rw [hr,mul_assoc])) hest.small hest.le (hest.control q)
    (hest.energy q ch.bound hin hF)
  intro i
  exact (le_add_of_nonneg_right (half_pos m.step).le).trans ((m.span i).2.trans hbs)

end SingleControl.Clock
