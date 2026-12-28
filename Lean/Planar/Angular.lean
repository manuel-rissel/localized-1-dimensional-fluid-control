module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Profile
public import Planar.PlaneMoment

/-! # Weighted curl of the profile

The integration by parts calculation adapts Boundary.MomentumJet
to the quadratic angular test function.
-/
@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace
variable {Ω Γ : Set Plane}

/-- The angular moment of the vorticity. -/
def moment (o : Plane) (v : X Ω) : ℝ :=
  ∫ x in Ω, Profile.sq (x-o) * curl Ω v x

private theorem test_pair_integrable {f g : Plane → Vec} (hf : Continuous f)
    (hg : Continuous g) (hk : HasCompactSupport g) :
    Integrable (fun x => ⟪f x,g x⟫_ℝ) := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport g) hk
  intro x hx
  by_contra hy
  exact hx (by change ⟪f x,g x⟫_ℝ = 0; rw [image_eq_zero_of_notMem_tsupport hy,inner_zero_right])


set_option maxHeartbeats 1300000 in
/-- Weighted curl of a compact test, integrated by parts on the domain. -/
theorem compact_moment (dom : Domain Ω Γ) (o : Plane) {φ : Plane → Vec}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0)
    {w : X Ω} (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] φ) :
    moment o w = -2 * ∫ x, (x-o).1 * φ x 1 - (x-o).2 * φ x 0 := by
  obtain ⟨v,hv,hD⟩ := test_jet dom.isOpen hφ hk hs hd
  have he := val_injective dom.isOpen (Lp.ext (hw.trans hv.symm))
  rw [he]
  let q := fun x : Plane => Profile.sq (x-o)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)
  let e (i : Fin 2) : Plane → Vec := fun _ => EuclideanSpace.single i (1 : ℝ)
  let f (i j : Fin 2) (x : Plane) := ⟪fderiv ℝ (q • e j) x (axis i),φ x⟫_ℝ
  let g (i j : Fin 2) (x : Plane) := ⟪(q • e j) x, fderiv ℝ φ x (axis i)⟫_ℝ
  have he (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (q • e i) := hq.smul contDiff_const
  have hf (i j : Fin 2) : IntegrableOn (f i j) Ω :=
    (test_pair_integrable (((he j).continuous_fderiv (by simp)).clm_apply continuous_const)
      hφ.continuous hk).integrableOn
  have hg (i j : Fin 2) : IntegrableOn (g i j) Ω :=
    (test_pair_integrable (he j).continuous
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hk.fderiv_apply ℝ _)).integrableOn
  have hb (i j : Fin 2) : (∫ x in Ω, g i j x) = -(∫ x in Ω, f i j x) :=
    test_parts hφ hk hs i (he j)
  have hdq (i j : Fin 2) (x : Plane) :
      fderiv ℝ (q • e j) x (axis i) = fderiv ℝ q x (axis i) • e j x :=
    congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
      ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (e j x)).fderiv
  have dq (x d : Plane) : fderiv ℝ q x d = 2 * ((x-o).1*d.1 + (x-o).2*d.2) := by
    have hx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const o.1).pow 2
    have hy := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const o.2).pow 2
    have h := hx.add hy
    change HasFDerivAt q _ x at h
    rw [h.fderiv]
    simp
    ring
  let D (i j : Fin 2) := component Ω j (v.val i.succ)
  have dc (i j : Fin 2) : ⇑(D i j) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ φ x (axis i) j := by
    filter_upwards [component_ae Ω j (v.val i.succ), hD i] with x hx hdx
    exact hx.trans (congrArg (fun y : Vec => y j) hdx)
  have hc : ⇑(curl Ω v) =ᵐ[volume.restrict Ω] fun x => D 0 1 x - D 1 0 x :=
    Lp.coeFn_sub (D 0 1) (D 1 0)
  let A := fun x : Plane => (x-o).1 * φ x 1 - (x-o).2 * φ x 0
  have hz (x : Plane) (hx : x ∉ Ω) : A x = 0 := by
    have heq : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))
    simp [A,heq]
  calc
    moment o v = ∫ x in Ω, g 0 1 x - g 1 0 x := by
      apply integral_congr_ae
      filter_upwards [hc,dc 0 1,dc 1 0] with x hc' ha hb'
      have eval (i : Fin 2) : (q • e i) x = q x • (e i x) := rfl
      simp only [hc',ha,hb',g,eval,e,real_inner_smul_left,
        EuclideanSpace.inner_single_left,map_one,one_mul,mul_sub,q]
    _ = -(∫ x in Ω, f 0 1 x - f 1 0 x) := by
      rw [integral_sub (hg 0 1) (hg 1 0),integral_sub (hf 0 1) (hf 1 0),hb,hb]
      ring
    _ = -(∫ x in Ω, 2 * A x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      simp only [f,hdq,dq,real_inner_smul_left,e,EuclideanSpace.inner_single_left,
        map_one,one_mul]
      simp [axis,A]
      ring
    _ = -2 * ∫ x, A x := by
      rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero hz,neg_mul]

/-- The angular obstruction is excluded for every disk centre. -/
theorem profile_moment_neg (dom : Domain Ω Γ) {a : ℝ} {z : Plane} (ha : 0 < a)
    (hs : tsupport (Profile.W a z) ⊆ Ω) {w : X Ω}
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) (o : Plane) :
    moment o w < 0 := by
  rw [compact_moment dom o (Profile.smooth ha z) (Profile.compact ha z) hs
    (Profile.solenoidal ha z) hw]
  apply mul_neg_of_neg_of_pos (by norm_num)
  simpa [Profile.angular,Profile.W,vectorEquiv_apply,vector] using Profile.angular_pos ha z o

end Planar.Interior
