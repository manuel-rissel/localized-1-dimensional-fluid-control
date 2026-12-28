module

public import SingleControl.PulseVariableLoad
public import SingleControl.PulseConvergence
import Mathlib.Tactic.Abel

/-!
# Subsequence passage for varying initial velocity, load and drift
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1500000

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {T Δ C K M : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}
  {l : VelocityInterpolation (interior A) K} {x : H (interior A)}
  {F : Load (interior A) T} {B : V (interior A) T →L[ℝ] Load (interior A) T}

  {x' : ℕ → H (interior A)} {F' : ℕ → Load (interior A) T}
  {B' : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}

private theorem variable_modes {ι : Type*} [Fintype ι] {p : ι → Slot}
    {Z₀ : ℝ → Scalar (interior A)} {a : Auxiliary dom T Δ C M p Z₀}
    {v : V (interior A) T} {D : Load (interior A) T} {y : H (interior A)}
    (eq : a.Equation l y v D) (m : DirichletModes (interior A)) (i : m.ι) :
    ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val (interior A) (v t)⟫_ℝ =
      dom.coeff m x (rhs l 1 v D) i t +
      (⟪(m.velocity i).val,y - x⟫_ℝ +
       (a.prefixJump t (curl (interior A) (dom.modeJet m i)) -
        a.prefixFlux t (testGradient (dom.modeJet m i)))) := by
  filter_upwards [eq.modes m i] with t h
  rw [h,Domain.coeff,Domain.coeff,inner_sub_right]
  abel

theorem Auxiliary.variable_identify (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (u : ℕ → V (interior A) T)
    (eq : ∀ n, (q n).Equation l (x' n) (u n) (F' n+B' n (u n)))
    (hx' : Tendsto x' atTop (𝓝 x))
    (hload : ∀ (φ : ℕ → ℕ) (w : V (interior A) T), StrictMono φ →
      (∀ L : V (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w))) →
      ∀ L : Load (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (F' (φ n)+B' (φ n) (u (φ n))))
        atTop (𝓝 (L (F+B w))))
    (hT : 0 ≤ T) (hx : x ∈ Solenoidal (interior A))
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hb : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (u n)‖ ≤ M)
    (D : Load (interior A) T)
    (hi : ∀ z : X (interior A), ∀ t ∈ Icc 0 T,
      Tendsto (fun n => (q n).prefixJump t (curl (interior A) z) -
        (q n).prefixFlux t (testGradient z)) atTop (𝓝 (∫ r in (0:ℝ)..t, D r z))) :
    ∃ (φ : ℕ → ℕ) (w : V (interior A) T), StrictMono φ ∧
      Tendsto (fun n => (val (interior A)).compLpL 2 (time T) (u (φ n))) atTop
        (𝓝 ((val (interior A)).compLpL 2 (time T) w)) ∧
      (∀ L : V (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w))) ∧
      Solves l 1 x B (F+D) w := by
  refine (dirichlet_modes dom.isOpen dom.bounded).elim fun m => ?_
  have hC := (q 0).weights.factor
  refine (velocity_compact dom m hT hC u
    (fun n t => recover dom (Z n t)) hb (fun n => (eq n).represents) hs
    (fun i => ⟨_,variationCost_nonneg dom hC _,fun n => (q n).mode_variation m i⟩)).elim
      fun φ hlim => ?_
  refine hlim.elim fun w hw => ?_
  have hφ := hw.1
  have hv := hw.2.1
  have hg := hw.2.2.2
  refine ⟨φ,w,hφ,hv,hg,?_⟩
  have hd := hload φ w hφ hg
  have he (n : ℕ) : ∀ᵐ r ∂time T, ‖val (interior A) (u (φ n) r)‖ ≤ C := by
    filter_upwards [(eq (φ n)).represents,ae_restrict_mem measurableSet_Icc] with t h ht
    rw [h]
    exact hs _ t ht
  let J (n : ℕ) (i : m.ι) (t : ℝ) :=
    ⟪(m.velocity i).val,x' (φ n) - x⟫_ℝ +
      ((q (φ n)).prefixJump t (curl (interior A) (dom.modeJet m i)) -
      (q (φ n)).prefixFlux t (testGradient (dom.modeJet m i)))
  have hu := passage dom m l 1 hT hx (u ∘ φ) w
    (fun n => F' (φ n)+B' (φ n) (u (φ n))) (F+B w) D
    he (fun n => hb (φ n)) hv hg hd J (by
      intro i t ht
      have hz := (tendsto_const_nhds (x := (m.velocity i).val)).inner (𝕜 := ℝ)
        ((hx'.comp hφ.tendsto_atTop).sub_const x)
      simpa only [Function.comp_apply,sub_self,inner_zero_right,zero_add,J] using
        hz.add ((hi (dom.modeJet m i) t ht).comp hφ.tendsto_atTop)) (fun n => variable_modes (x := x) (eq (φ n)) m)
  unfold Solves
  rw [add_right_comm]
  exact hu

end SingleControl.Pulse.Cartesian
