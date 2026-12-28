module
public import SingleControl.WallReflectionData

/-!
# Cartesian calculus for a line reflection

Both entries of the derivative index and the physical vector are
transformed. Their actions on the stress and on the curl are different.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}

namespace Mirror
variable (S : Mirror)


theorem act_twice (x : Plane) : S.act (S.act x) = x := by
  simp only [act,vectorEquiv.apply_symm_apply,add_sub_cancel_right,S.invol _,
    sub_add_cancel,vectorEquiv.symm_apply_apply]

theorem act_regular : ContDiff ℝ ∞ S.act :=
  vectorEquiv.symm.contDiff.comp ((S.L.toContinuousLinearEquiv.contDiff.comp
    (vectorEquiv.contDiff.sub contDiff_const)).add contDiff_const)

def spatialMap : Plane ≃ₜ Plane where
  toFun := S.act
  invFun := S.act
  left_inv := S.act_twice
  right_inv := S.act_twice
  continuous_toFun := S.act_regular.continuous
  continuous_invFun := S.act_regular.continuous

theorem act_volume : MeasurePreserving S.act := by
  have h : MeasurePreserving (fun v : Vec => v - S.o) := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-S.o)
  exact product_volume.comp ((measurePreserving_add_right volume S.o).comp
    (S.L.measurePreserving.comp (h.comp plane_volume)))

theorem preserve (ho : IsOpen Ω) (h : MapsTo S.act Ω Ω) :
    MeasurePreserving S.act (volume.restrict Ω) (volume.restrict Ω) := by
  have he : S.act ⁻¹' Ω = Ω := by
    ext x
    exact ⟨fun hx => S.act_twice x ▸ h hx,fun hx => h hx⟩
  have hm := S.act_volume.restrict_preimage ho.measurableSet
  rwa [he] at hm

theorem self_adjoint (u v : Vec) : ⟪S.L u,v⟫_ℝ = ⟪u,S.L v⟫_ℝ := by
  simpa only [S.invol v] using S.L.inner_map_map u (S.L v)

theorem coeff_symm (i j : Fin 2) : S.L (unit i) j = S.L (unit j) i := by
  simpa [unit,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using
    S.self_adjoint (unit i) (unit j)

private theorem unit_turn : turn (unit 0) = unit 1 := by
  ext i
  fin_cases i <;> simp [unit]

theorem coeff_diag : S.L (unit 1) 1 = -S.L (unit 0) 0 := by
  rw [← unit_turn,S.anti,PiLp.neg_apply,turn_one]

theorem coeff_sq : (S.L (unit 0) 0)^2 + (S.L (unit 0) 1)^2 = 1 := by
  have h := congrArg (fun x : ℝ => x^2) (S.L.norm_map (unit 0))
  simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two] at h
  simpa [unit] using h

theorem coord (v : Vec) (i : Fin 2) :
    S.L v i = S.L (unit i) 0 * v 0 + S.L (unit i) 1 * v 1 := by
  have h := S.self_adjoint (unit i) v
  rw [show ⟪unit i,S.L v⟫_ℝ = S.L v i by
    simp [unit,EuclideanSpace.inner_single_left]] at h
  rw [← h]
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

def mix {E : Type} [Add E] [SMul ℝ E] (i : Fin 2) (x y : E) : E :=
  S.L (unit i) 0 • x + S.L (unit i) 1 • y

theorem mix_scalar (v : Vec) (i : Fin 2) :
    S.mix i (v 0) (v 1) = S.L v i := by
  rw [mix,S.coord v i,smul_eq_mul,smul_eq_mul]

theorem trace_mix (u v : Vec) :
    S.L (S.mix 0 u v) 0 + S.L (S.mix 1 u v) 1 = u 0 + v 1 := by
  rw [S.coord (S.mix 0 u v) 0,S.coord (S.mix 1 u v) 1]
  simp only [mix,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,S.coeff_diag,S.coeff_symm 1 0]
  linear_combination (u 0 + v 1) * S.coeff_sq

theorem curl_mix (u v : Vec) :
    S.L (S.mix 0 u v) 1 - S.L (S.mix 1 u v) 0 = -(u 1 - v 0) := by
  rw [S.coord (S.mix 0 u v) 1,S.coord (S.mix 1 u v) 0]
  simp only [mix,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,S.coeff_diag,S.coeff_symm 1 0]
  linear_combination (v 0 - u 1) * S.coeff_sq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pull_deriv {f : Plane → E} (hf : ContDiff ℝ ∞ f) (x : Plane) (i : Fin 2) :
    fderiv ℝ (f ∘ S.act) x (axis i) =
      S.mix i (fderiv ℝ f (S.act x) (axis 0)) (fderiv ℝ f (S.act x) (axis 1)) := by
  let A := vectorEquiv.symm.toContinuousLinearMap.comp
    (S.L.toContinuousLinearEquiv.toContinuousLinearMap.comp vectorEquiv.toContinuousLinearMap)
  have hs : HasFDerivAt S.act A x := by
    have h := ((S.L.toContinuousLinearEquiv.hasFDerivAt).comp x
      ((vectorEquiv.hasFDerivAt).sub_const S.o)).add_const S.o
    exact (vectorEquiv.symm.hasFDerivAt).comp x h
  have ha : A (axis i) = S.mix i (axis 0) (axis 1) := by
    apply vectorEquiv.injective
    simp only [A,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      vectorEquiv.apply_symm_apply,e_axis,mix,map_add,map_smul]
    ext j
    fin_cases j <;> simp [unit]
  rw [fderiv_comp x (hf.differentiable (by simp) _) hs.differentiableAt,
    hs.fderiv,ContinuousLinearMap.comp_apply,ha,mix,mix,map_add,map_smul,map_smul]

theorem pull_gradient {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    gradient (f ∘ S.act) x = S.L (gradient f (S.act x)) := by
  ext i
  rw [← S.mix_scalar]
  fin_cases i <;> simp [gradient_zero,gradient_one]
  · exact S.pull_deriv hf x 0
  · exact S.pull_deriv hf x 1

def reflectTest (f : Plane → Vec) (x : Plane) := S.L (f (S.act x))

theorem test_deriv {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (x : Plane) (i : Fin 2) :
    fderiv ℝ (S.reflectTest f) x (axis i) =
      S.L (S.mix i (fderiv ℝ f (S.act x) (axis 0)) (fderiv ℝ f (S.act x) (axis 1))) := by
  change fderiv ℝ (S.L.toContinuousLinearEquiv ∘ (f ∘ S.act)) x (axis i) = _
  rw [fderiv_comp x S.L.toContinuousLinearEquiv.differentiableAt
    ((hf.comp S.act_regular).differentiable (by simp) x),
    S.L.toContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,S.pull_deriv hf]
  rfl

theorem test_divergence {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    divergence (S.reflectTest f) x = divergence f (S.act x) := by
  simp only [divergence,Fin.sum_univ_two,S.test_deriv hf,S.trace_mix]

end Mirror
end SingleControl.Reflection
