module
public import SingleControl.Theorems.WeakNeumannGreen
public import SingleControl.MotionUniqueGradient

/-! # The scalar components of a general velocity jet -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace Planar.Interior SingleControl.Wall.Kinetic
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {z : H¹(region Ω)} {φ : Plane → ℝ}
  {u : H1 Ω} {v : Fin 2 → H¹(region Ω)}

private theorem row (u : H1 Ω) (j : Fin 2) :
    Interior (component Ω j (u.val 0))
      (vectorField (fun i : Fin 2 => component Ω j (u.val i.succ))) := by
  intro i q hq hk hs
  let e : Plane → Vec := fun _ => unit j
  have he (x : Plane) : fderiv ℝ (q • e) x (axis i) = fderiv ℝ q x (axis i) • unit j :=
    congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
      ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv
  have h := (mem_H1_iff Ω u.val).mp u.property (q • e) (hq.smul contDiff_const)
    hk.smul_right ((tsupport_smul_subset_left q e).trans hs) i
  rw [← add_eq_zero_iff_eq_neg,add_comm,add_eq_zero_iff_eq_neg] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [component_ae Ω j (u.val 0)] with x hx
    simp [he,hx,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]
  filter_upwards [vectorField_ae (fun i : Fin 2 => component Ω j (u.val i.succ)),
    component_ae Ω j (u.val i.succ)] with x hx hy
  rw [hx i,hy]
  simp [e,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]

def Components (dom : Domain Ω Γ) (u : H1 Ω) (v : Fin 2 → H¹(region Ω)) : Prop :=
  ∀ i, ⇑(base dom (v i)) =ᵐ[volume.restrict Ω] fun x => u.val 0 x i

theorem components (dom : Domain Ω Γ) (u : H1 Ω) : ∃ v, Components dom u v := by
  have h (j : Fin 2) : ∃ z : H¹(region Ω),
      ⇑(base dom z) =ᵐ[volume.restrict Ω] fun x => u.val 0 x j := by
    let a := component Ω j (u.val 0)
    let D := vectorField (fun i : Fin 2 => component Ω j (u.val i.succ))
    obtain ⟨z,hz,_⟩ := exists_of_weakGradient
      ((Lp.memLp a).comp_measurePreserving (inverse_volume dom.isOpen))
      (velocity_memLp dom.isOpen D) ((row u j).weak dom.isOpen)
    refine ⟨z,((scalar_ae dom _).trans ((coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hz)).trans ?_⟩
    filter_upwards [component_ae Ω j (u.val 0)] with x hx
    simpa [Function.comp_def,a] using hx
  choose v hv using h
  exact ⟨v,hv⟩

theorem Components.normal_sum (h : Components dom u v) (z : H¹(region Ω)) :
    normal dom (u.val 0) z = ⟪diff dom 0 z,base dom (v 0)⟫_ℝ +
      ⟪diff dom 1 z,base dom (v 1)⟫_ℝ := by
  change ⟪u.val 0,grad dom z⟫_ℝ = _
  have hi (a b : Scalar Ω) : Integrable (fun x => ⟪a x,b x⟫_ℝ) (volume.restrict Ω) := by
    simp only [Real.inner_apply]
    exact (Lp.memLp a).integrable_mul (Lp.memLp b)
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add (hi _ _) (hi _ _)]
  apply integral_congr_ae
  filter_upwards [h 0,h 1,diff_ae dom z 0,diff_ae dom z 1] with x h₀ h₁ hx hy
  simp [h₀,h₁,hx,hy,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem Restricts.grad_test (hz : Restricts dom z φ) (hk : HasCompactSupport φ) :
    grad dom z = gradTest Ω φ hz.smooth hk := by
  apply Lp.ext
  filter_upwards [gradTest_ae Ω φ hz.smooth hk,ae_all_iff.mpr (diff_ae dom z),
    ae_all_iff.mpr hz.derivative] with x hx he hd
  rw [hx]
  ext i
  rw [← he i,hd i]
  fin_cases i <;> simp [axis]

end SingleControl.Theorems.WeakNeumann
