module
public import SingleControl.HeightTopologyAxis
public import SingleControl.OutletExampleProfiles

/-! # A circular domain of arbitrary positive radius -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary LocalizedBoundary.HalfPlane
open SingleControl.Reflection
open scoped InnerProductSpace Real

namespace Circle
variable {R : ℝ}

def domain (R : ℝ) := plane.symm ⁻¹' Metric.ball (0:ℂ) R
def level (R : ℝ) (x : Plane) := x.1^2 + x.2^2 - R^2

theorem wall (hR : 0 < R) (x : Plane) :
    x ∈ frontier (domain R) ↔ ‖plane.symm x‖ = R := by
  have h : frontier (domain R) = plane.symm ⁻¹' Metric.sphere (0:ℂ) R := by
    rw [← frontier_ball 0 hR.ne']
    exact (plane.symm.toHomeomorph.preimage_frontier _).symm
  rw [h,mem_preimage,mem_sphere_zero_iff_norm]

theorem level_eq (R : ℝ) (x : Plane) : level R x = ‖plane.symm x‖ ^ 2 - R^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change level R x = x.1*x.1 + x.2*x.2 - R^2
  simp [level,pow_two]

theorem inside (hR : 0 < R) (x : Plane) : x ∈ domain R ↔ level R x < 0 := by
  rw [domain,mem_preimage,mem_ball_zero_iff,level_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (plane.symm x)]

theorem gradient_eq (R : ℝ) (x : Plane) : Spatial.gradient (level R) x = (2:ℝ) • vector x := by
  have h (v : Plane) : fderiv ℝ (level R) x v = 2*x.1*v.1 + 2*x.2*v.2 := by
    have hf := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)).sub_const (R^2)
    change HasFDerivAt (level R) _ x at hf
    rw [hf.fderiv]
    simp
  ext i
  fin_cases i <;> simp [Spatial.gradient,h,vector]

theorem gradient_ne (hR : 0 < R) (x : Plane) (hx : x ∈ frontier (domain R)) :
    Spatial.gradient (level R) x ≠ 0 := by
  rw [gradient_eq]
  apply smul_ne_zero (by norm_num)
  change vectorEquiv x ≠ 0
  exact fun h => hR.ne (by simpa [vectorEquiv.map_eq_zero_iff.mp h] using (wall hR x).mp hx)

theorem smooth (hR : 0 < R) : Domain (domain R) (frontier (domain R)) := by
  have ho : IsOpen (domain R) := Metric.isOpen_ball.preimage plane.symm.continuous
  have hn : (domain R).Nonempty := ⟨0,by simp [domain,hR]⟩
  have hb : Bornology.IsBounded (domain R) := by
    apply ((isCompact_closedBall (0:ℂ) R).image plane.continuous).isBounded.subset
    exact fun x hx => ⟨plane.symm x,Metric.ball_subset_closedBall hx,plane.apply_symm_apply x⟩
  have hconv : Convex ℝ (domain R) := (convex_ball (0:ℂ) R).linear_preimage
    plane.symm.toLinearEquiv.toLinearMap
  let := hconv.contractibleSpace hn
  refine ⟨ho,hb,hn,inferInstance,?_,⟨univ,isOpen_univ,by simp⟩,?_⟩
  · intro x hx
    exact ⟨level R,by unfold level; fun_prop,by rw [level_eq,(wall hR x).mp hx,sub_self],
      gradient_ne hR x hx,Eventually.of_forall (inside hR)⟩
  · exact ⟨plane (R:ℂ),(wall hR _).mpr (by rw [plane.symm_apply_apply,Complex.norm_real,
      Real.norm_of_nonneg hR.le])⟩

theorem diameter_maps (hR : 0 < R) : MapsTo OutletExample.diameter.act (domain R) (domain R) := by
  intro x hx
  rw [OutletExample.diameter_act,inside hR]
  simpa [level] using (inside hR x).mp hx

def radius (c : Arcs Ω Γ) := (c.d+c.e-c.L)/(2*π)

theorem radius_pos (c : Arcs Ω Γ) : 0 < radius c :=
  div_pos (by linarith [c.pos,c.gap,c.length_pos]) (by positivity)

theorem circumference (c : Arcs Ω Γ) : radius c * (2*π) = c.d+c.e-c.L :=
  div_mul_cancel₀ _ (by positivity)

def angle (c : Arcs Ω Γ) (x : ℝ) := (x-c.L/2)/radius c
def point (c : Arcs Ω Γ) (x : ℝ) : Plane :=
  (radius c * Real.cos (angle c x),radius c * Real.sin (angle c x))
def normal (c : Arcs Ω Γ) (x : ℝ) : Vec :=
  vector (Real.cos (angle c x),Real.sin (angle c x))

theorem point_wall (c : Arcs Ω Γ) (t : ℝ) : point c t ∈ frontier (domain (radius c)) := by
  rw [wall (radius_pos c)]
  have h : level (radius c) (point c t) = 0 := by
    simp only [level,point,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,sub_self]
  rw [level_eq,sub_eq_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (radius_pos c).le).mp h

theorem point_normal (c : Arcs Ω Γ) (t : ℝ) :
    normal c t = ‖Spatial.gradient (level (radius c)) (point c t)‖⁻¹ •
      Spatial.gradient (level (radius c)) (point c t) := by
  have hv : vector (point c t) = radius c • normal c t := by
    ext i
    fin_cases i <;> simp [normal,point,vector]
  have hn : ‖normal c t‖ = 1 := by
    have he : ⟪normal c t,normal c t⟫_ℝ = 1 := by
      rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
      simp [normal,vector,← sq,Real.cos_sq_add_sin_sq]
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (normal c t)]
  have h := radius_pos c
  have he : Spatial.gradient (level (radius c)) (point c t) = (2 * radius c) • normal c t := by
    rw [gradient_eq,hv,smul_smul]
  rw [he,norm_smul,hn,mul_one,Real.norm_of_nonneg (by positivity),
    smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

end Circle
end SingleControl.HeightTopology
