module
public import SingleControl.Theorems.WeakNeumannData
public import SingleControl.MotionCurl

/-! # Recovery from curl and a possibly nonsmooth normal trace

For an arbitrary solenoidal H¹ velocity, its weak normal trace is an
intrinsic boundary functional on H¹ test functions. Removing the tangent
curl reconstruction leaves the gradient of the normalized harmonic
potential for precisely this functional.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {Q : H¹(region Ω) →L[ℝ] ℝ} {p : H¹(region Ω)} {u v : H1 Ω}

/-- The Green identity implies harmonicity in distributions. -/
theorem Solves.harmonic (h : Solves dom Q p) (hb : Balanced dom Q) :
    DriftCompare.Sol (grad dom p) := by
  intro q hq hk hs
  have h₂ : MemLp q 2 (volume.restrict Ω) := hq.continuous.memLp_of_hasCompactSupport hk
  have hr : Represents (h₂.toLp q) q := ⟨hq,hk,hs,h₂.coeFn_toLp.symm⟩
  let w : TestSpace Ω := ⟨h₂.toLp q,q,hr⟩
  have he : representative Ω w = q := (representative_represents w).unique hr
  have hw : testGrad Ω w = gradTest Ω q hq hk := by
    apply Lp.ext
    exact (gradTest_ae Ω _ (representative_represents w).1 (representative_represents w).2.1).trans
      ((congrArg Spatial.gradient he).eventuallyEq.trans (gradTest_ae Ω q hq hk).symm)
  obtain ⟨z,hz⟩ := Pressure.smooth_pull dom.isOpen hq hk
  change grad dom z = _ at hz
  rw [← hz,real_inner_comm,h.green]
  exact hb z ((testGrad Ω).range.le_topologicalClosure ⟨w,hw.trans hz.symm⟩)

/-- A tangent field has zero flux against all scalar Sobolev tests. -/
theorem normal_tangent (dom : Domain Ω Γ) (w : X Ω) :
    normal dom (val Ω w) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [normal_apply]
  exact dom.weak_gradient_skew w (baseRepresentative z) (∇ z)
    (Lp.memLp (wkpBaseCoordinateCLM z)) (Lp.memLp (∇ z)) (hasWeakDerivativeOn_wkpGradientCLM z)

theorem tangent_iff (dom : Domain Ω Γ) (u : H1 Ω) :
    u.val 0 ∈ Solenoidal Ω ↔ normal dom (u.val 0) = 0 := by
  refine ⟨fun hu => normal_tangent dom ⟨u.val,u.property,hu⟩,?_⟩
  intro hn q hq hk
  obtain ⟨z,hz⟩ := Pressure.smooth_pull dom.isOpen hq hk
  rw [← hz,real_inner_comm]
  exact DFunLike.congr_fun hn z

/-- Equality of weak normal data means the difference is tangent. -/
theorem normal_eq_iff (dom : Domain Ω Γ) (u v : H1 Ω) :
    normal dom (u.val 0) = normal dom (v.val 0) ↔ u.val 0 - v.val 0 ∈ Solenoidal Ω := by
  change _ ↔ (u - v).val 0 ∈ Solenoidal Ω
  rw [tangent_iff dom,← sub_eq_zero]
  have he : normal dom (u.val 0) - normal dom (v.val 0) = normal dom ((u-v).val 0) := by
    apply ContinuousLinearMap.ext
    intro z
    change ⟪u.val 0,grad dom z⟫_ℝ - ⟪v.val 0,grad dom z⟫_ℝ =
      ⟪u.val 0 - v.val 0,grad dom z⟫_ℝ
    rw [inner_sub_left]
  rw [he]

/-- A zero-curl H¹ field has a normalized potential. There is no
restriction on its normal trace. -/
theorem potential (dom : Domain Ω Γ) (hu : curlJet Ω u.val = 0) :
    ∃ p : H¹(region Ω), (∫ x in region Ω, wkpBaseCoordinateCLM p x) = 0 ∧
      grad dom p = u.val 0 := by
  have hc : Pressure.Closed (u.val 0) := by
    intro q
    rw [pairing_turnField]
    exact (MotionCurl.turn_force _ q).symm.trans
      ((curl_force u ((isCurl_iff _ _).mpr hu) q).trans (by rw [inner_zero_right,neg_zero]))
  obtain ⟨P,hP,h⟩ := Pressure.potential dom
  exact ⟨P _,hP _,h _ hc⟩

/-- For a smooth prescribed datum, the classical harmonic velocity
used in the wall evolution is the gradient of this Neumann solution. -/
theorem classical_gradient {q : Plane → ℝ} (h : Planar.WallData.IsPotential dom q v)
    (hu : Planar.WallData.Prescribed dom q u) :
    normal dom (u.val 0) = normal dom (v.val 0) ∧
      ∃ p, Solves dom (normal dom (u.val 0)) p ∧ grad dom p = v.val 0 := by
  have hn := (normal_eq_iff dom u v).mpr (hu.difference h.prescribed)
  obtain ⟨p,hp,he⟩ := potential dom h.irrotational
  refine ⟨hn,p,⟨hp,fun z => ?_⟩,he⟩
  rw [he,hn]
  rfl

/-- Removing the tangent part preserves all the normal pairings. -/
theorem normal_sub_tangent (dom : Domain Ω Γ) (u : H1 Ω) (w : Scalar Ω) :
    normal dom ((u - dom.tangent w).val 0) = normal dom (u.val 0) := by
  apply ContinuousLinearMap.ext
  intro z
  have he : ⟪(dom.tangent w).val 0,grad dom z⟫_ℝ = 0 :=
    DFunLike.congr_fun (normal_tangent dom (reconstruction dom.curl_bijective w)) z
  change ⟪u.val 0 - (dom.tangent w).val 0,grad dom z⟫_ℝ = _
  rw [inner_sub_left,he,sub_zero]
  rfl

/-- A fixed weak normal datum determines the curl-free H¹ correction
independently of the velocity from which that datum is read. -/
theorem Solves.recover (h : Solves dom Q p) (hu : normal dom (u.val 0) = Q) :
    grad dom p = (u - dom.tangent (curlJet Ω u.val)).val 0 := by
  let w := curlJet Ω u.val
  have hc : curlJet Ω (u - dom.tangent w).val = 0 := by
    rw [Submodule.coe_sub,map_sub,Planar.WallData.curl_tangent]
    exact sub_self w
  obtain ⟨r,hr,he⟩ := potential dom hc
  have h' : Solves dom Q r := by
    refine ⟨hr,fun z => ?_⟩
    rw [he]
    exact DFunLike.congr_fun ((normal_sub_tangent dom u w).trans hu) z
  rw [h.unique h']
  exact he

/-- Uniqueness at fixed curl and fixed weak trace uses the two-sided
inverse of curl on tangent velocities. -/
theorem unique (hn : normal dom (u.val 0) = normal dom (v.val 0))
    (hc : curlJet Ω u.val = curlJet Ω v.val) : u = v := by
  have ht := (normal_eq_iff dom u v).mp hn
  let w : X Ω := ⟨(u-v).val,(u-v).property,ht⟩
  have hw : curl Ω w = 0 := by
    change curlJet Ω (u.val-v.val) = _
    rw [map_sub,hc,sub_self]
  have h0 := dom.curl_bijective.1 (hw.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Subtype.ext (congrArg (fun z : X Ω => z.val) h0))

/-- Lemma 3.1 for the normal trace of any divergence-free H¹ velocity.
The same normalized harmonic gradient works for all square-integrable
curls. Both the trace and the reconstruction are asserted on the full
Sobolev spaces. -/
theorem lemma_3_1 (dom : Domain Ω Γ) (u : H1 Ω) (hu : DriftCompare.Sol (u.val 0)) :
    let Q := normal dom (u.val 0)
    Balanced dom Q ∧ ∃ p : H¹(region Ω), Solves dom Q p ∧
      (∀ r, Solves dom Q r → r = p) ∧ DriftCompare.Sol (grad dom p) ∧
      ∃ U : H1 Ω, U.val 0 = grad dom p ∧ curlJet Ω U.val = 0 ∧
        normal dom (U.val 0) = Q ∧ u = U + dom.tangent (curlJet Ω u.val) ∧
        ∀ w : Scalar Ω, ∀ v : H1 Ω,
          normal dom (v.val 0) = Q ∧ IsCurl v w ↔ v = U + dom.tangent w := by
  intro Q
  have hb := normal_balanced dom hu
  obtain ⟨p,hp,he⟩ := neumann hb
  let U := u - dom.tangent (curlJet Ω u.val)
  have hc : curlJet Ω U.val = 0 := by
    unfold U
    rw [Submodule.coe_sub,map_sub,Planar.WallData.curl_tangent,sub_self]
  have hU : normal dom (U.val 0) = Q := normal_sub_tangent dom u _
  refine ⟨hb,p,hp,he,hp.harmonic hb,U,(hp.recover (u := u) rfl).symm,hc,hU,
    (sub_add_cancel _ _).symm,fun w v => ?_⟩
  have hn : normal dom ((U + dom.tangent w).val 0) = Q := by
    rw [← normal_sub_tangent dom (U + dom.tangent w) w,add_sub_cancel_right]
    exact hU
  have hw : curlJet Ω (U + dom.tangent w).val = w := by
    rw [Submodule.coe_add,map_add,hc,Planar.WallData.curl_tangent,zero_add]
  exact ⟨fun h => unique (h.1.trans hn.symm) (((isCurl_iff _ _).mp h.2).trans hw.symm),
    fun h => h.symm ▸ And.intro hn ((isCurl_iff _ _).mpr hw)⟩

end SingleControl.Theorems.WeakNeumann
