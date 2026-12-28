module
public import Boundary.WallPath
public import Boundary.BalanceContraction

/-!
# Superposition for a common drift

Once the velocity has been fixed, the scalar equation is linear. Smooth
extensions of the wall data add and scale together with the scalar and
its gradient. The remainder stays in the closed Dirichlet graph.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace ContDiff

variable {Ω : Set Plane}

namespace LiftGraph
variable {z v : Scalar Ω} {G V : H Ω} {f g : Plane → ℝ}

theorem add (p : LiftGraph z G f) (q : LiftGraph v V g) :
    LiftGraph (z+v) (G+V) (fun x => f x + g x) := by
  obtain ⟨hf,u,A,hu,he,hd⟩ := p
  obtain ⟨hg,w,B,hw,he',hd'⟩ := q
  refine ⟨hf.add hg,u+w,A+B,?_,?_,?_⟩
  · obtain ⟨a,ha,hA⟩ := hu
    obtain ⟨b,hb,hB⟩ := hw
    exact ⟨fun n => a n + b n,ha.add hb,(hA.add hB).congr (fun n => (map_add _ _ _).symm)⟩
  · filter_upwards [he,he',Lp.coeFn_add z v,Lp.coeFn_add u w] with x hx hx' hz hu'
    rw [hz,hu',Pi.add_apply,Pi.add_apply,hx,hx']
    abel
  · filter_upwards [hd,hd',Lp.coeFn_add G V,Lp.coeFn_add A B] with x hx hx' hG hA
    have hgrad : gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
      change gradMap (fderiv ℝ (f+g) x) = gradMap (fderiv ℝ f x) + gradMap (fderiv ℝ g x)
      rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),map_add]
    rw [hG,hA,Pi.add_apply,Pi.add_apply,hx,hx',hgrad]
    abel

theorem smul (p : LiftGraph z G f) (r : ℝ) :
    LiftGraph (r • z) (r • G) (fun x => r * f x) := by
  obtain ⟨hf,u,A,hu,he,hd⟩ := p
  refine ⟨contDiff_const.mul hf,r • u,r • A,?_,?_,?_⟩
  · obtain ⟨a,ha,hA⟩ := hu
    exact ⟨fun n => r • a n,ha.const_smul r,
      (hA.const_smul r).congr (fun n => (map_smul _ _ _).symm)⟩
  · filter_upwards [he,Lp.coeFn_smul r z,Lp.coeFn_smul r u] with x hx hz hu'
    rw [hz,hu',Pi.smul_apply,Pi.smul_apply,hx,smul_add,smul_eq_mul r (f x)]
  · filter_upwards [hd,Lp.coeFn_smul r G,Lp.coeFn_smul r A] with x hx hG hA
    have hgrad : gradient (fun y => r * f y) x = r • gradient f x := by
      change gradMap (fderiv ℝ (fun y => r * f y) x) = r • gradMap (fderiv ℝ f x)
      rw [fderiv_const_mul (hf.differentiable (by simp) x) r,map_smul]
    rw [hG,hA,Pi.smul_apply,Pi.smul_apply,hx,hgrad,smul_add]

end LiftGraph

variable {κ ν b S δ : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {f g : ℝ → Plane → ℝ}

private theorem flux_integrable {A : ℝ → H Ω}
    (ha : MemLp A 2 (volume.restrict (Icc 0 S))) {t : ℝ} (ht : t ∈ Icc 0 S) :
    IntervalIntegrable A volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (IntegrableOn.mono_set (ha.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))

theorem WeakDirichlet.wall (h : WeakDirichlet ν b S δ (0 : ℝ → H Ω) D z G) :
    WallPath (δ*ν) S D z G (fun _ _ => 0) := by
  refine ⟨h.continuous,?_,h.dissipation,h.drift,h.bound,?_⟩
  · filter_upwards [h.gradient] with t ht
    refine ⟨contDiff_const,z t,G t,ht,?_,?_⟩
    · exact Eventually.of_forall fun _ => (add_zero _).symm
    · exact Eventually.of_forall fun x => by simp [Spatial.gradient]
  intro q t ht
  have hi := flux_integrable (h.transport.sub (h.dissipation.const_smul (δ*ν))) ht
  refine (h.equation q t ht).trans (Eq.trans ?_
    ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi))
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Pi.zero_apply,inner_zero_left,mul_zero,sub_zero,innerSL_apply_apply,
    inner_sub_right,real_inner_smul_right]

theorem WallPath.add (p : WallPath κ S D z G f) (q : WallPath κ S D v V g) :
    WallPath κ S D (z+v) (G+V) (fun t x => f t x + g t x) := by
  refine ⟨p.continuous.add q.continuous,?_,p.dissipation.add q.dissipation,p.drift,p.bound,?_⟩
  · filter_upwards [p.gradient,q.gradient] with t hp hq using hp.add hq
  intro u t ht
  have h₁ : (z+v) t - (z+v) 0 = (z t - z 0) + (v t - v 0) := by
    simp only [Pi.add_apply]
    abel
  have h₂ (s : ℝ) : D s ((z+v) s) - κ • (G+V) s =
      (D s (z s) - κ • G s) + (D s (v s) - κ • V s) := by
    simp only [Pi.add_apply,map_add,smul_add]
    abel
  simp_rw [h₁,h₂]
  rw [intervalIntegral.integral_add (flux_integrable p.flux ht) (flux_integrable q.flux ht),
    inner_add_right,inner_add_right,p.equation u t ht,q.equation u t ht]

theorem WallPath.smul (p : WallPath κ S D z G f) (r : ℝ) :
    WallPath κ S D (r • z) (r • G) (fun t x => r * f t x) := by
  refine ⟨p.continuous.const_smul r,?_,p.dissipation.const_smul r,p.drift,p.bound,?_⟩
  · filter_upwards [p.gradient] with t hp using hp.smul r
  intro u t ht
  have he (s : ℝ) : D s ((r • z) s) - κ • (r • G) s = r • (D s (z s) - κ • G s) := by
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_sub,smul_comm κ r]
  simp_rw [he]
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,intervalIntegral.integral_smul,
    real_inner_smul_right,real_inner_smul_right,p.equation u t ht]

theorem WallPath.neg (p : WallPath κ S D z G f) :
    WallPath κ S D (-z) (-G) (fun t x => -f t x) := by
  simpa only [neg_one_smul,neg_one_mul] using p.smul (-1)

end LocalizedBoundary
