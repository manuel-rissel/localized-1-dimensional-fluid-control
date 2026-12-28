module
public import SingleControl.ConeBalance
public import Planar.WallEvolution.Rule
public import SingleControl.UniformReturnGrowth

/-! The pressure-free velocity equation for smooth comparison curves. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution

private theorem skew_flux (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (u : X Ω)
    {z p : Scalar Ω} {G D : H Ω} (hz : DirichletGraph z G) (hp : DirichletGraph p D) :
    ⟪G,advect u p⟫_ℝ = -⟪D,advect u z⟫_ℝ := by
  have he : advect u (z - p) = advect u z - advect u p := by
    apply Lp.ext
    filter_upwards [advect_ae l u (hz.sub hp),advect_ae l u hz,advect_ae l u hp,
      Lp.coeFn_sub z p,Lp.coeFn_sub (advect u z) (advect u p)] with y hy hu hq hs hd
    rw [hy,hs,hd,Pi.sub_apply,Pi.sub_apply,hu,hq,sub_smul]
  have hc := dom.advect_cancel u (hz.sub hp)
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right,
    dom.advect_cancel u hz, dom.advect_cancel u hp] at hc
  linarith

theorem drift_pairing (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (ν : ℝ) {Q : Data Ω} (hQ : Q ∈ valid dom) (v : X Ω) :
    ⟪val Ω v,curlVelocity dom (drift ν Q)⟫_ℝ =
      -(ν * ⟪curl Ω v,Q.1⟫_ℝ) - convectionForm l (state dom Q) (state dom Q) v := by
  obtain ⟨q,rfl⟩ := hQ
  let u := reconstruction dom.curl_bijective q.val
  obtain ⟨z,G,hz,hg⟩ := Cone.Rough.poisson_velocity dom v
  have ht : convectionForm l u u v = -⟪z,coupling dom q q.val⟫_ℝ := by
    have hu : curl Ω u = q.val := curl_reconstruction _ _
    rw [dom.rotational_convection l u v (advect u q.val) (by
      rw [hu]
      exact advect_ae l u (Planar.Interior.Seed.graph q)), hg,turnField_inner,
      skew_flux dom l u hz.graph (Planar.Interior.Seed.graph q),
      test_advection dom q u hz.graph,hu]
  have hp : ⟪z,lap q⟫_ℝ = ⟪curl Ω v,q.val⟫_ℝ := by
    have hs := (Planar.Interior.Seed.graph q).energy_test hz
    rw [real_inner_comm, real_inner_comm (curl Ω v)] at hs
    exact neg_injective ((lap_pairing q hz.graph).symm.trans hs)
  change ⟪val Ω v,val Ω (reconstruction dom.curl_bijective
      (ν • lap q - coupling dom q q.val))⟫_ℝ =
    -(ν * ⟪curl Ω v,q.val⟫_ℝ) - convectionForm l u u v
  rw [ht,hg,Cone.Rough.poisson_pair dom hz.graph,curl_reconstruction,inner_sub_right,
    real_inner_smul_right,hp]
  ring

/-- Force for the reference curve, including the complete projected drift. -/
def required (dom : Domain Ω Γ) (ν : ℝ) (q : ℝ → Data Ω) (r : ℝ → Scalar Ω)
    (t : ℝ) : H Ω := curlVelocity dom (r t - drift ν (q t))

variable {q : ℝ → Data Ω} {r : ℝ → Scalar Ω}

theorem required_continuous (dom : Domain Ω Γ) (ν : ℝ)
    (hq : Continuous q) (hr : Continuous r) : Continuous (required dom ν q r) :=
  (curlVelocity dom).continuous.comp (hr.sub ((drift_continuous ν).comp hq))

theorem required_mem (dom : Domain Ω Γ) (ν T : ℝ)
    (hq : Continuous q) (hr : Continuous r) :
    MemLp (required dom ν q r) 2 (volume.restrict (Icc (0:ℝ) T)) :=
  (required_continuous dom ν hq hr).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)

def reference (dom : Domain Ω Γ) (ν T : ℝ)
    (hq : Continuous q) (hr : Continuous r)
    (hd : ∀ t, HasDerivAt (fun s => (q s).1) (r t) t)
    (hv : ∀ t ∈ Icc 0 T, q t ∈ valid dom) :
    EnergyVelocity Ω ν T (curlVelocity dom (q 0).1) (required dom ν q r) where
  U t := curlVelocity dom (q t).1
  w t := state dom (q t)
  continuous := ((curlVelocity dom).continuous.comp hq.fst).continuousOn
  initial := rfl
  tangent t _ := (state dom (q t)).property.2
  energy := ((reconstruction dom.curl_bijective).continuous.comp hq.fst).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)
  agrees := EventuallyEq.rfl
  equation := by
    intro K l t ht v
    let A := (innerSL ℝ (val Ω v)).comp (curlVelocity dom)
    have he : (∫ s in (0:ℝ)..t, A (r s)) = A (q t).1 - A (q 0).1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => A (q x).1)
        (fun s _ => A.hasFDerivAt.comp_hasDerivAt s (hd s))
        ((A.continuous.comp hr).intervalIntegrable _ _)
    rw [← sub_eq_iff_eq_add',show ⟪val Ω v,curlVelocity dom (q t).1⟫_ℝ -
      ⟪val Ω v,curlVelocity dom (q 0).1⟫_ℝ = _ from he.symm]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hq' := hv s ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only
    rw [velocityRHS_apply,required,map_sub,inner_sub_right,drift_pairing dom l ν hq',
      show curl Ω (state dom (q s)) = (q s).1 from curl_reconstruction _ _]
    change ⟪val Ω v,curlVelocity dom (r s)⟫_ℝ = _
    ring

end SingleControl.UniformReturn
