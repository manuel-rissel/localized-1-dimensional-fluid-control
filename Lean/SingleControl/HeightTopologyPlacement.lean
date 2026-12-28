module
public import SingleControl.HeightTopologyDisk

/-! # Antipodal placement of any two prescribed arclength intervals -/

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

theorem point_inj (c : Arcs Ω Γ) : InjOn (point c) (Icc 0 c.e) := by
  intro x hx y hy he
  have hp := radius_pos c
  have hc : Real.cos (angle c x) = Real.cos (angle c y) :=
    mul_left_cancel₀ hp.ne' (congrArg Prod.fst he)
  have hs : Real.sin (angle c x) = Real.sin (angle c y) :=
    mul_left_cancel₀ hp.ne' (congrArg Prod.snd he)
  have hh : Real.cos (angle c x - angle c y) = 1 := by
    rw [Real.cos_sub,hc,hs,← sq,← sq,add_comm]
    exact Real.sin_sq_add_cos_sq _
  have hu (x y : ℝ) (hx : x ∈ Icc 0 c.e) (hy : y ∈ Icc 0 c.e) :
      angle c x - angle c y < 2 * π := by
    rw [angle,angle,← sub_div,div_lt_iff₀ hp,mul_comm (2 * π),circumference]
    linarith [c.gap,hx.2,hy.1]
  have h₁ := hu x y hx hy
  have h₂ := hu y x hy hx
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h₁).mp hh
  rw [sub_eq_zero,angle,angle,div_left_inj' hp.ne',sub_left_inj] at hz
  exact hz

theorem point_deriv (c : Arcs Ω Γ) (x : ℝ) :
    vector (deriv (point c) x) = turn (normal c x) := by
  have hp := radius_pos c
  have hd : HasDerivAt (angle c) (1/radius c) x :=
    ((hasDerivAt_id' x).sub_const (c.L/2)).div_const _
  have he : HasDerivAt (point c)
      (radius c * (-Real.sin (angle c x) * (1/radius c)),
       radius c * (Real.cos (angle c x) * (1/radius c))) x :=
    (hd.cos.const_mul _).prodMk (hd.sin.const_mul _)
  rw [he.deriv]
  ext i
  fin_cases i <;> simp [normal,vector] <;> field_simp

def arcs (c : Arcs Ω Γ) : Arcs (domain (radius c)) (frontier (domain (radius c))) where
  L := c.L
  d := c.d
  e := c.e
  pos := c.pos
  gap := c.gap
  length_pos := c.length_pos
  ξ := point c
  n := normal c
  smooth := by unfold point angle; fun_prop
  regular := by
    refine vectorEquiv.contDiff.comp (f := fun x => (Real.cos (angle c x),Real.sin (angle c x))) ?_
    unfold angle
    fun_prop
  inj := (point_inj c).mono (union_subset (Icc_subset_Icc_right (c.gap.trans c.length_pos).le)
    (Icc_subset_Icc_left (c.pos.trans c.gap).le))
  wall := fun t _ => point_wall c t
  oriented := fun t _ => point_deriv c t
  normal := fun t _ => ⟨level (radius c),by unfold level; fun_prop,
    by rw [level_eq,(wall (radius_pos c) _).mp (point_wall c t),sub_self],
    gradient_ne (radius_pos c) _ (point_wall c t),Eventually.of_forall (inside (radius_pos c)),
    point_normal c t⟩

def placed (p : Densities c) : Densities (arcs c) :=
  ⟨p.u,p.v,p.smooth_u,p.smooth_v,p.in_pos,p.in_off,p.out_pos,p.out_off,p.mass_u,p.mass_v⟩

theorem antipodal (c : Arcs Ω Γ) : reverses OutletExample.diameter (arcs c) := by
  refine ⟨diameter_maps (radius_pos c),?_,?_⟩
  · intro x _
    change point c (c.L-x) = OutletExample.diameter.act (point c x)
    have he : angle c (c.L-x) = -angle c x := by unfold angle; ring
    rw [OutletExample.diameter_act]
    simp only [point,he,Real.cos_neg,Real.sin_neg,mul_neg]
  intro x _
  change point c (c.d+c.e-x) = OutletExample.diameter.act (point c x)
  have he : angle c (c.d+c.e-x) = 2*π-angle c x := by
    rw [angle,angle,div_eq_iff (radius_pos c).ne',sub_mul,div_mul_cancel₀ _ (radius_pos c).ne',
      mul_comm (2*π),circumference]
    ring
  rw [OutletExample.diameter_act]
  simp only [point,he,Real.cos_two_pi_sub,Real.sin_two_pi_sub,mul_neg]

theorem obstructed {φ : ℝ → ℝ} (ht : Trace c φ) (he : evenPair p φ) :
    ¬ Steering (placed p) φ := by
  have ht' : Trace (arcs c) φ := ⟨ht.smooth,ht.off⟩
  have hS : Geometric OutletExample.diameter (placed p) φ :=
    (geometric_iff ht').mpr ⟨antipodal c,he⟩
  intro hs
  exact noReflection_iff.mp (hs.noReflection (smooth (radius_pos c)) ht') ⟨_,hS.symmetric⟩

end Circle
end SingleControl.HeightTopology
