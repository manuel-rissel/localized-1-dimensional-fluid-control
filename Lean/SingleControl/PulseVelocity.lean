module

public import SingleControl.PulseMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform velocity bound

The Dirichlet potential of a packet is Lipschitz with a constant
independent of radius. Both components of its rotated gradient are
therefore bounded throughout the fluid.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K C : ℝ} {A E : Set Plane} {ψ p : Plane → ℝ} {f : Frame L}
  {x y : Plane}

def velocity (ψ : Plane → ℝ) (x : Plane) : Plane :=
  rotate (fderiv ℝ ψ x (1,0),fderiv ℝ ψ x (0,1))

theorem velocity_dot (ψ φ : Plane → ℝ) (x : Plane) :
    dot (velocity ψ x) (velocity φ x) = gradPair ψ φ x := by
  simp [dot,velocity,rotate,gradPair,add_comm]

namespace GradientData
variable (h : GradientData A ψ ρ C)
include h

private lemma penalty_bounds {d : ℝ} (hd : d ∈ Icc 0 ρ) :
    2*C*d ≤ penalty ρ C d ∧ penalty ρ C d ≤ (4*C+4)*d := by
  have hp := h.pos
  have hc := h.nn
  have h₁ : d^2/(4*ρ) ≤ d/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hd.2 hd.1]
  unfold penalty
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ hc,hd.1,mul_nonneg hc hd.1]
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

private lemma boundary_excess (hx : x ∈ A) (hy : y ∈ A) (hd : axisDist x y ≤ ρ)
    (hm : IsMaxOn (excess ρ C ψ) (pairs A ρ) (x,y)) :
    excess ρ C ψ (x,y) ≤ 0 := by
  have h₁ := (h.penalty_bounds ⟨axisDist_nn x y,hd⟩).1
  have h₂ : C*axisDist x y ≤ penalty ρ C (axisDist x y) := by
    nlinarith [mul_nonneg h.nn (axisDist_nn x y)]
  rcases hd.eq_or_lt with he|hlt
  · change ψ x - ψ y - penalty ρ C (axisDist x y) ≤ 0
    rw [he] at h₁ ⊢
    linarith [(abs_le.mp (h.bound x hx)).2,(abs_le.mp (h.bound y hy)).1]
  · by_cases hi : x ∈ interior A
    · by_cases hj : y ∈ interior A
      · exact h.interior_excess hi hj hlt hm
      · have hf : y ∈ frontier A := ⟨subset_closure hy,hj⟩
        exact sub_nonpos.mpr ((le_abs_self _).trans ((h.wall x hx y hf).trans h₂))
    · have hf : x ∈ frontier A := ⟨subset_closure hx,hi⟩
      have hh := h.wall y hy x hf
      rw [axisDist_swap y x,abs_sub_comm] at hh
      exact sub_nonpos.mpr ((le_abs_self _).trans (hh.trans h₂))

private lemma oriented (hx : x ∈ A) (hy : y ∈ A) (hd : axisDist x y ≤ ρ) :
    ψ x-ψ y ≤ (4*C+4)*axisDist x y := by
  have hc : IsCompact (pairs A ρ) := (h.compact.prod h.compact).inter_right
    (isClosed_le (by unfold axisDist; fun_prop) continuous_const)
  have hm : (x,y) ∈ pairs A ρ := ⟨⟨hx,hy⟩,hd⟩
  have hf : Continuous (excess ρ C ψ) := by
    have hψ := h.regular.continuous
    unfold excess penalty axisDist
    fun_prop
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hd'⟩,he⟩ := hc.exists_isMaxOn ⟨(x,y),hm⟩ hf.continuousOn
  have hh : excess ρ C ψ (x,y) ≤ 0 := (he hm).trans (h.boundary_excess hu hv hd' he)
  exact (sub_nonpos.mp hh).trans (h.penalty_bounds ⟨axisDist_nn _ _,hd⟩).2

theorem lipschitz (hx : x ∈ A) (hy : y ∈ A) :
    |ψ x-ψ y| ≤ (4*C+4)*axisDist x y := by
  by_cases hd : axisDist x y ≤ ρ
  · have he := h.oriented hy hx (by rwa [axisDist_swap])
    rw [axisDist_swap y x] at he
    exact abs_le.mpr ⟨by linarith,h.oriented hx hy hd⟩
  · refine (abs_sub _ _).trans ?_
    nlinarith [h.bound x hx,h.bound y hy,axisDist_nn x y,
      mul_le_mul_of_nonneg_left (le_of_not_ge hd) h.nn,mul_nonneg h.nn (axisDist_nn x y)]

private lemma axis_bound (hx : x ∈ interior A) (v : Plane) (hv : v = (1,0) ∨ v = (0,1)) :
    |fderiv ℝ ψ x v| ≤ 4*C+4 := by
  have ht := (h.regular.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (line_deriv x v 0)
  have hl : Tendsto (line x v) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x v 0).continuousAt.tendsto
  rw [line_zero] at ht
  rw [← Real.norm_eq_abs]
  have hc := h.nn
  refine ht.le_of_lip' (by positivity) ?_
  filter_upwards [hl.eventually (mem_interior_iff_mem_nhds.mp hx)] with t hmem
  simp only [Function.comp_apply,line_zero,Real.norm_eq_abs,sub_zero]
  refine (h.lipschitz hmem (interior_subset hx)).trans_eq ?_
  rcases hv with rfl|rfl <;> simp [axisDist,line]

theorem velocity_bound (hx : x ∈ interior A) : ‖velocity ψ x‖ ≤ 4*C+4 := by
  simp only [velocity,rotate,Prod.norm_def,norm_neg,Real.norm_eq_abs]
  exact max_le (h.axis_bound hx _ (Or.inr rfl)) (h.axis_bound hx _ (Or.inl rfl))

end GradientData

theorem Tube.velocity_estimate (T : Tube f A E δ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p ψ : Plane → ℝ,
    Envelope f A E δ ρ K p → Stream A p ψ → ∀ x ∈ interior A, ‖velocity ψ x‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := T.gradient_data K hK
  refine ⟨4*B+4,by positivity,?_⟩
  filter_upwards [hb] with ρ h
  intro p ψ hp hs x hx
  exact (h p ψ hp hs).velocity_bound hx

end SingleControl.Pulse.Cartesian
