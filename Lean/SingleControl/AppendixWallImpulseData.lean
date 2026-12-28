module
public import SingleControl.PulseVariableGraph
public import SingleControl.PulseVariableTerminal
public import SingleControl.PulseCoast
public import Mathlib.Tactic.Abel

/-! # Auxiliary velocity balances and variation estimates for impulsive flows -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {Ω Γ : Set Plane} {K T C M N b : ℝ}
  {dom : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω} {w : V Ω T}
  {x' : ℕ → H Ω} {x : H Ω} {J : ℕ → ℝ → X Ω → ℝ}
  {F' D' : ℕ → Load Ω T} {F D : Load Ω T}
  {B' : ℕ → V Ω T →L[ℝ] Load Ω T} {B : V Ω T →L[ℝ] Load Ω T}
  {d : ℕ → Lp ℝ 2 (time T)}
  {f' : ℕ → Lp (H Ω) 2 (time T)} {f : Lp (H Ω) 2 (time T)}

/-- The uniform energy, variation and weak evolution properties after packet subtraction.
Here `J` comprises all cumulative changes other than the background load `F'`. -/
structure Impulse (m : DirichletModes Ω) (l : VelocityInterpolation Ω K) (C M : ℝ)
    (u : ℕ → V Ω T) (U : ℕ → ℝ → H Ω) (x' : ℕ → H Ω)
    (F' : ℕ → Load Ω T) (J : ℕ → ℝ → X Ω → ℝ) : Prop where
  nn : 0 ≤ C
  represents : ∀ n, ∀ᵐ t ∂time T, val Ω (u n t) = U n t
  tangent : ∀ n, ∀ t ∈ Icc 0 T, U n t ∈ Solenoidal Ω
  bound : ∀ n, ∀ t ∈ Icc 0 T, ‖U n t‖ ≤ C
  curlBound : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M
  variation : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ n, Variation T L (fun t => ⟪U n t,(m.velocity i).val⟫_ℝ)
  equation : ∀ n, ∀ t ∈ Icc 0 T, ∀ z : X Ω,
    ⟪val Ω z,U n t⟫_ℝ = ⟪val Ω z,x' n⟫_ℝ + (∫ r in (0:ℝ)..t, rhs l 1 (u n) (F' n) r z) + J n t z

variable (a : Impulse m l C M u U x' F' J)
include a

theorem Impulse.essential (n : ℕ) : ∀ᵐ t ∂time T, ‖val Ω (u n t)‖ ≤ C := by
  filter_upwards [a.represents n,ae_restrict_mem measurableSet_Icc] with t h ht
  rw [h]
  exact a.bound n t ht

theorem Impulse.modes (dom : Domain Ω Γ) (x : H Ω) (n : ℕ) (i : m.ι) :
    ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (u n t)⟫_ℝ =
      dom.coeff m x (rhs l 1 (u n) (F' n)) i t +
      (⟪(m.velocity i).val,x' n - x⟫_ℝ + J n t (dom.modeJet m i)) := by
  filter_upwards [a.represents n,ae_restrict_mem measurableSet_Icc] with t h ht
  have he := a.equation n t ht (dom.modeJet m i)
  rw [dom.modeJet_val] at he
  rw [h,he,Domain.coeff,inner_sub_right]
  abel

theorem Impulse.free (hb : 0 ≤ b) (hf : ∀ n, BodyOnly b (F' n) (f' n))
    (hj : ∀ n, ∀ t ∈ Icc b T, J n t = J n b) (n : ℕ) :
    FinalBalance l b (f' n) (u n) (U n) := by
  refine final_balance (x := x' n) hb (hf n)
    (fun t ht => a.tangent n t (Icc_subset_Icc_left hb ht))
    (EventuallyEq.symm (a.represents n)) ⟨C,a.essential n⟩ (J n b) ?_
  intro t ht z
  rw [← hj n t ht]
  exact a.equation n t (Icc_subset_Icc_left hb ht) z

theorem Impulse.compact (dom : Domain Ω Γ) (hT : 0 ≤ T) (φ : ℕ → ℕ) :
    ∃ (σ : ℕ → ℕ) (w : V Ω T), StrictMono σ ∧
      Tendsto (fun n => (val Ω).compLpL 2 (time T) (u (φ (σ n)))) atTop
        (𝓝 ((val Ω).compLpL 2 (time T) w)) ∧
      ‖(curl Ω).compLpL 2 (time T) w‖ ≤ M ∧
      ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ (σ n)))) atTop (𝓝 (L w)) := by
  refine velocity_compact dom m hT a.nn (u ∘ φ) (U ∘ φ) (fun n => a.curlBound (φ n))
    (fun n => a.represents (φ n)) (fun n => a.bound (φ n)) ?_
  intro i
  obtain ⟨L,hL,h⟩ := a.variation i
  exact ⟨L,hL,fun n => h (φ n)⟩

end SingleControl.AppendixWall
