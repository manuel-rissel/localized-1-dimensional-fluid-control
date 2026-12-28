module

public import SingleControl.PulseWallLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A two-point comparison for Cartesian gradients

In the differing coordinate, move the two arguments in opposite
directions. In the other coordinate move them together. Summing the
second derivative inequalities recovers the difference of Laplacians.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary.Spatial (Plane)

variable {ρ C : ℝ} {A : Set Plane} {ψ : Plane → ℝ} {x y : Plane}

namespace GradientData

def penalty (ρ C d : ℝ) : ℝ := (4*C+4)*(d-d^2/(4*ρ))

def excess (ρ C : ℝ) (ψ : Plane → ℝ) (p : Plane × Plane) : ℝ :=
  ψ p.1-ψ p.2-penalty ρ C (axisDist p.1 p.2)

def pairs (A : Set Plane) (ρ : ℝ) : Set (Plane × Plane) :=
  (A ×ˢ A) ∩ {p | axisDist p.1 p.2 ≤ ρ}

def line (x v : Plane) (t : ℝ) : Plane := x + t • v

@[simp] lemma line_zero (x v : Plane) : line x v 0 = x := by simp [line]

lemma line_deriv (x v : Plane) (t : ℝ) : HasDerivAt (line x v) v t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x

private lemma second_line (h : ContDiff ℝ 2 ψ) (x v : Plane) :
    HasDerivAt (fun t => fderiv ℝ ψ (line x v t) v) (Hess ψ x v v) 0 := by
  have hh := ((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    (line x v 0)).hasFDerivAt
  have hw := (hh.comp_hasDerivAt 0 (line_deriv x v 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simpa only [line_zero,map_zero,add_zero,Hess] using! hw

private lemma affine_penalty (d k t : ℝ) :
    HasDerivAt (fun t => penalty ρ C (d+k*t))
      ((4*C+4)*(k-2*(d+k*t)*k/(4*ρ))) t := by
  have he := ((hasDerivAt_id' t).const_mul k).const_add d
  have hh := (he.sub ((he.pow 2).div_const (4*ρ))).const_mul (4*C+4)
  refine hh.congr_deriv ?_
  simp

private lemma affine_second (d k : ℝ) :
    HasDerivAt (fun t => (4*C+4)*(k-2*(d+k*t)*k/(4*ρ)))
      (-(4*C+4)*k^2/(2*ρ)) 0 := by
  have he := ((hasDerivAt_id' (0 : ℝ)).const_mul k).const_add d
  have hh := (((((he.const_mul 2).mul_const k).div_const (4*ρ)).const_sub k).const_mul (4*C+4))
  refine hh.congr_deriv ?_
  ring

lemma reflect_second (h : GradientData A ψ ρ C)
    (hx : x ∈ interior A) (hy : y ∈ interior A) (hd : axisDist x y < ρ)
    (hm : IsMaxOn (excess ρ C ψ) (pairs A ρ) (x,y))
    (u v : Plane) (k : ℝ)
    (hk : ∀ᶠ t : ℝ in 𝓝 0, axisDist (line x u t) (line y v t) = axisDist x y+k*t) :
    Hess ψ x u u - Hess ψ y v v ≤ -(4*C+4)*k^2/(2*ρ) := by
  let d := axisDist x y
  let F := fun t => ψ (line x u t) - ψ (line y v t) - penalty ρ C (d+k*t)
  let G := fun t => fderiv ℝ ψ (line x u t) u - fderiv ℝ ψ (line y v t) v -
    (4*C+4)*(k-2*(d+k*t)*k/(4*ρ))
  have hm' : IsLocalMax F 0 := by
    have ht (x v : Plane) : Tendsto (line x v) (𝓝 0) (𝓝 x) := by
      simpa using (line_deriv x v 0).continuousAt.tendsto
    have htd : Tendsto (fun t => d+k*t) (𝓝 0) (𝓝 d) := by
      simpa using (show Continuous (fun t => d+k*t) by fun_prop).tendsto 0
    filter_upwards [hk,(ht x u).eventually (mem_interior_iff_mem_nhds.mp hx),
      (ht y v).eventually (mem_interior_iff_mem_nhds.mp hy),
      htd.eventually (gt_mem_nhds hd)] with t hh hu hv hlt
    have hp : (line x u t,line y v t) ∈ pairs A ρ := ⟨⟨hu,hv⟩,hh.trans_le hlt.le⟩
    simpa only [F,line_zero,mul_zero,add_zero,d,excess,hh,Set.mem_ofPred_eq] using hm hp
  have hd₁ (t : ℝ) : HasDerivAt F (G t) t :=
    (((h.regular.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (line_deriv x u t)).sub ((h.regular.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (line_deriv y v t))).sub (affine_penalty d k t)
  have hd₂ : HasDerivAt G (Hess ψ x u u - Hess ψ y v v - (-(4*C+4)*k^2/(2*ρ))) 0 :=
    ((second_line h.regular x u).sub (second_line h.regular y v)).sub (affine_second d k)
  exact sub_nonpos.mp (second_local hm' (Eventually.of_forall hd₁) hd₂).2

private lemma crossing {a b : ℝ} (hne : a ≠ b) :
    ∃ k : ℝ, k^2 = 4 ∧ ∀ᶠ t : ℝ in 𝓝 0, |a+t-(b-t)| = |a-b|+k*t := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨-2,by norm_num,?_⟩
    filter_upwards [gt_mem_nhds (show 0 < (b-a)/2 by linarith)] with t ht
    rw [abs_of_neg (show a+t-(b-t) < 0 by linarith),abs_of_neg (sub_neg.mpr h)]
    ring
  · refine ⟨2,by norm_num,?_⟩
    filter_upwards [lt_mem_nhds (show (b-a)/2 < 0 by linarith)] with t ht
    rw [abs_of_pos (show 0 < a+t-(b-t) by linarith),abs_of_pos (sub_pos.mpr h)]
    ring

private lemma reflect_trace (h : GradientData A ψ ρ C)
    (hx : x ∈ interior A) (hy : y ∈ interior A) (hd : axisDist x y < ρ)
    (hm : IsMaxOn (excess ρ C ψ) (pairs A ρ) (x,y))
    (hne : x ≠ y) :
    laplace ψ x - laplace ψ y ≤ -(4*C+4)*4/(2*ρ) := by
  have hs (v : Plane) : Hess ψ x v v - Hess ψ y v v ≤ 0 := by
    have hh := h.reflect_second hx hy hd hm v v 0 (Eventually.of_forall fun t => by
      simp [line,axisDist,add_sub_add_right_eq_sub])
    simpa using hh
  have hr (v : Plane) (k : ℝ) (hk : k^2 = 4)
      (he : ∀ᶠ t : ℝ in 𝓝 0, axisDist (line x v t) (line y (-v) t) = axisDist x y+k*t) :
      Hess ψ x v v - Hess ψ y v v ≤ -(4*C+4)*4/(2*ρ) := by
    simpa [hk] using h.reflect_second hx hy hd hm v (-v) k he
  unfold laplace
  by_cases he : x.1 = y.1
  · obtain ⟨k,hk,hh⟩ := crossing (show x.2 ≠ y.2 from fun h => hne (Prod.ext he h))
    have hm' : ∀ᶠ t : ℝ in 𝓝 0,
        axisDist (line x (0,1) t) (line y (-(0,1)) t) = axisDist x y+k*t := by
      filter_upwards [hh] with t ht
      simp [line,axisDist,← sub_eq_add_neg,ht,add_assoc]
    linarith [hr (0,1) k hk hm',hs (1,0)]
  · obtain ⟨k,hk,hh⟩ := crossing he
    have hm' : ∀ᶠ t : ℝ in 𝓝 0,
        axisDist (line x (1,0) t) (line y (-(1,0)) t) = axisDist x y+k*t := by
      filter_upwards [hh] with t ht
      simp [line,axisDist,← sub_eq_add_neg,ht,add_right_comm]
    linarith [hr (1,0) k hk hm',hs (0,1)]

lemma interior_excess (h : GradientData A ψ ρ C)
    (hx : x ∈ interior A) (hy : y ∈ interior A) (hd : axisDist x y < ρ)
    (hm : IsMaxOn (excess ρ C ψ) (pairs A ρ) (x,y)) :
    excess ρ C ψ (x,y) ≤ 0 := by
  by_cases he : x = y
  · subst y
    simp [excess,penalty,axisDist]
  · have hb := h.reflect_trace hx hy hd hm he
    have h₁ := (abs_le.mp (h.source x hx)).1
    have h₂ := (abs_le.mp (h.source y hy)).2
    have hp := h.pos
    field_simp at h₁ h₂ hb
    linarith [h.nn]

end GradientData
end SingleControl.Pulse.Cartesian
