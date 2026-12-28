module
public import SingleControl.MeshEnergyLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Weak flux for a pulse with nonzero signed integral -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {Ω Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain Ω Γ} {z ψ z₁ : Scalar Ω} {V H₀ D₀ D₁ : H Ω}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar Ω} {P G L F : ℝ → H Ω}

def signedAdvection (s : Pulse.Slot) (Q : ℝ → Scalar Ω) (V : H Ω) (P : ℝ → H Ω)
    (b : ℝ → ℝ) := P - SlotEnergy.extend s (signedDrift b V Q)

def net (s : Pulse.Slot) (Q : ℝ → Scalar Ω) (V : H Ω) (F G P L : ℝ → H Ω)
    (a b : ℝ → ℝ) (H₀ : H Ω) (t : ℝ) :=
  signedAdvection s Q V P b t - diffusion s L G t + turnField Ω (F t) + deriv a t • H₀

theorem cut_sub (s : Pulse.Slot) (P L : ℝ → H Ω) (t : ℝ) :
    SlotEnergy.extend s (P-L) t = SlotEnergy.extend s P t - SlotEnergy.extend s L t := by
  by_cases ht : t ∈ Flux.times s.stop s.r <;> simp [SlotEnergy.extend,ht]

theorem local_balance (m : Local dom s g V a b c z z₁ D₀ D₁ W F G P)
    (hz : 0 ≤ origin s g) (hg : 0 ≤ g)
    (hq : PassiveFlux s Q (signedDrift b V Q-L))
    (hp : WeakPoisson z ψ H₀) (ha : ContDiff ℝ ∞ a) :
    MemLp (net s Q V F G P L a b H₀ ∘ shift s g) 2 (time (span s g)) ∧
    WeakFlux (span s g) (lifted s Q W a z ∘ shift s g) (net s Q V F G P L a b H₀ ∘ shift s g) := by
  have hc : MemLp (fun t => -(deriv a t • H₀)) 2 (time s.stop) :=
    ((ha.continuous_deriv (by simp)).smul (continuous_const (y := H₀))).neg.continuousOn.memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hq' := extend_flux hq (hz.trans (sub_le_self _ hg))
  have h₁ := m.square
  have h₂ := shift_square hz le_rfl (extend_square hq.square s.stop)
  have h₃ := shift_square hz le_rfl hc
  have he : net s Q V F G P L a b H₀ ∘ shift s g =
      (((fun t => P t-G t+turnField Ω (F t)) ∘ shift s g) -
        SlotEnergy.extend s (signedDrift b V Q-L) ∘ shift s g) -
          (fun t => -(deriv a t • H₀)) ∘ shift s g := by
    ext1 t
    simp only [Function.comp_apply,net,signedAdvection,diffusion,Pi.sub_apply,cut_sub]
    abel
  rw [he]
  exact ⟨(h₁.sub h₂).sub h₃,(m.weak.sub
    (shift_flux hz le_rfl hg hq' (extend_square hq.square s.stop)) h₁ h₂).sub
    (shift_flux hz le_rfl hg (lift_flux hp ha s.stop) hc) (h₁.sub h₂) h₃⟩

end SingleControl.Mesh.Energy
