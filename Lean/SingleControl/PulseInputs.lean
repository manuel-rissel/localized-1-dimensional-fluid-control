module

public import SingleControl.PulseVariablePrefix
public import SingleControl.PulseVariableCoast
public import SingleControl.PulseVariableLoad

/-!
# Inputs data, their limits and the effective terminal graph
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {T K M b : ℝ} {l : VelocityInterpolation Ω K}

structure Inputs (Ω : Set Plane) (T : ℝ) where
  x : H Ω
  F : Load Ω T
  B : V Ω T →L[ℝ] Load Ω T
  body : Lp (H Ω) 2 (time T)

namespace Inputs

structure Admissible (a : Inputs Ω T) (b M : ℝ) : Prop where
  initial : a.x ∈ Solenoidal Ω
  bounded : Bounded a.B M
  free : ∀ w, BodyOnly b (a.F+a.B w) a.body

structure Converges (u : ℕ → Inputs Ω T) (v : Inputs Ω T) : Prop where
  initial : Tendsto (fun n => (u n).x) atTop (𝓝 v.x)
  load : Tendsto (fun n => (u n).F) atTop (𝓝 v.F)
  drift : Tendsto (fun n => (u n).B) atTop (𝓝 v.B)
  body : Tendsto (fun n => (u n).body) atTop (𝓝 v.body)

set_option maxHeartbeats 2400000 in
theorem Converges.weak {a : ℕ → Inputs Ω T} {v : Inputs Ω T} (h : Converges a v)
    (dom : Domain Ω Γ) {u : ℕ → V Ω T} (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (φ : ℕ → ℕ) (w : V Ω T) (hφ : StrictMono φ)
    (hg : ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w))) :
    ∀ L : Load Ω T →L[ℝ] ℝ, Tendsto (fun n => L ((a (φ n)).F+(a (φ n)).B (u (φ n))))
        atTop (𝓝 (L (v.F+v.B w))) :=
  vary_rough_load dom (u := u ∘ φ) (w := w) (A := fun n => (a (φ n)).F)
    (D := fun n => (a (φ n)).B) (B := v.B) (F := v.F)
    (h.drift.comp hφ.tendsto_atTop) (h.load.comp hφ.tendsto_atTop) (fun n => hb (φ n)) hg

end Inputs

end SingleControl.Pulse.Cartesian
