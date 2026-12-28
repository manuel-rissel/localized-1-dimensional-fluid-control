module
public import SingleControl.TorusEvolutionClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Continuous dependence on the viscosity, initial condition and total force -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

variable {k : ℕ} {P : Type} [MetricSpace P] {v s₀ : P → ℝ} {l L : ℝ}

theorem speed_interval (hl : 0 < l) (hb : b ∈ Icc 0 T) (hp : ν ∈ Icc l L) :
    MapsTo (fun r => ν*r) (Icc b T) (Icc (l*b) (L*T)) := by
  intro r hr
  exact ⟨mul_le_mul hp.1 hr.1 hb.1 (hl.le.trans hp.1),
    mul_le_mul hp.2 hr.2 (hb.1.trans hr.1) (hl.le.trans (hp.1.trans hp.2))⟩

/-- On a compact viscosity interval all parameters may vary together.
The fixed observation segment starts at b, which may be zero when the
initial datum already has the requested order. The translated force is
extended by zero beyond T. Only the original force is used on each
physical interval of length d starting at s₀. -/
theorem family (hm : 1 ≤ m) (hj : j ≤ m) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hs : 0 < b ∨ k = j) (hl : 0 < l) (hL : l ≤ L) (hv : Continuous v)
    (hp : ∀ p, v p ∈ Icc l L) (hs₀ : Continuous s₀) (h₀ : ∀ p, 0 ≤ s₀ p)
    {x : P → Strong k} (hx : Continuous x) {f : P → Load (m-1) T} (hf : Continuous f) :
    ∃ (u : P → ℝ → L2) (w : P → Trace j b T) (z : P → Gradient j b T),
      Continuous w ∧ Continuous z ∧ ∀ p, Reads (u p) (w p) (z p) ∧
        ∀ d : ℝ, 0 ≤ d → s₀ p+d ≤ T → Solution (v p) d (forget k (x p).val)
          (fun t => force (f p) (s₀ p+t)) (u p) := by
  have hpos (p : P) := hl.trans_le (hp p).1
  have hx' := multiply_continuous (hv.inv₀ (fun p => (hpos p).ne')) hx
  have hf' := normalized_continuous (L*T) hv hpos hs₀ hf
  have hi : l*b ∈ Icc 0 (L*T) :=
    ⟨mul_nonneg hl.le hb.1,mul_le_mul hL hb.2 hb.1 (hl.le.trans hL)⟩
  obtain ⟨U,W,Z,hW,hZ,he⟩ := unit_solution hm hj (mul_pos (hl.trans_le hL) hT)
    hi (hs.imp_left (mul_pos hl)) hx' hf'
  obtain ⟨w,z,hw,hz,h⟩ := reparam_paths b T hv hpos
    (fun p => speed_interval hl hb (hp p)) hW hZ (fun p => (he p).2)
  refine ⟨fun p t => v p • U p (v p*t),w,z,hw,hz,fun p => ⟨h p,?_⟩⟩
  intro d hd hd'
  have hR : v p*d ≤ L*T := mul_le_mul (hp p).2 (by linarith [h₀ p]) hd (hl.le.trans hL)
  have hu := scaled_solution (hpos p) hd hR (he p).1
    (recover_force (hpos p) (h₀ p) hd' hR (f p))
  rw [multiply_val,Pi.inv_apply,smul_inv_smul₀ (hpos p).ne'] at hu
  exact hu

/-- Continuous paths in both norms on any fixed interval, including
order zero, initial regularity and the case of an arbitrary delay. -/
theorem trajectories (hm : 1 ≤ m) (hj : j ≤ m) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hs : 0 < b ∨ k = j) (hl : 0 < l) (hL : l ≤ L) (hv : Continuous v)
    (hp : ∀ p, v p ∈ Icc l L) {x : P → Strong k} (hx : Continuous x)
    {f : P → Load (m-1) T} (hf : Continuous f) :
    ∃ (u : P → ℝ → L2) (w : P → Trace j b T) (z : P → Gradient j b T),
      Continuous w ∧ Continuous z ∧ ∀ p, Reads (u p) (w p) (z p) ∧
        Solution (v p) T (forget k (x p).val) (force (f p)) (u p) := by
  obtain ⟨u,w,z,hw,hz,h⟩ := family hm hj hT hb hs hl hL hv hp
    (continuous_const (y := 0)) (fun _ => le_rfl) hx hf
  refine ⟨u,w,z,hw,hz,fun p => ⟨(h p).1,?_⟩⟩
  simpa only [zero_add] using (h p).2 T hT.le (by simp)

end SingleControl.TorusEvolution
