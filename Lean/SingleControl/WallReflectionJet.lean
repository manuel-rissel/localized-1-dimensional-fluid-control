module
public import SingleControl.WallReflectionFields

/-! # Covariance of weak derivatives and the sign of curl -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}

namespace Mirror
variable (S : Mirror)

variable (hm : MeasurePreserving S.act (volume.restrict Ω) (volume.restrict Ω))


theorem test_velocity {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    S.velocity hm (ofTest Ω f hf.continuous hk) =
      ofTest Ω (S.reflectTest f) (S.test_smooth hf).continuous (S.test_compact hk) := by
  apply Lp.ext
  have he : ⇑(ofTest Ω f hf.continuous hk) =ᵐ[volume.restrict Ω] f :=
    (hf.continuous.memLp_of_hasCompactSupport hk).coeFn_toLp
  have he' : ⇑(ofTest Ω (S.reflectTest f) (S.test_smooth hf).continuous (S.test_compact hk))
      =ᵐ[volume.restrict Ω] S.reflectTest f :=
    ((S.test_smooth hf).continuous.memLp_of_hasCompactSupport (S.test_compact hk)).coeFn_toLp
  filter_upwards [S.velocity_ae hm (ofTest Ω f hf.continuous hk),
    hm.quasiMeasurePreserving.ae_eq_comp he,he'] with x hx hy hz
  exact hx.trans ((congrArg S.L hy).trans hz.symm)

private theorem dir_ae {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (i : Fin 2) :
    ∀ᵐ x ∂volume.restrict Ω, dirTest Ω f hf hk i x = fderiv ℝ f x (axis i) :=
  (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hk.fderiv_apply ℝ (axis i))).coeFn_toLp

theorem dir_velocity {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (i : Fin 2) :
    S.velocity hm (dirTest Ω f hf hk i) =
      S.mix i (dirTest Ω (S.reflectTest f) (S.test_smooth hf) (S.test_compact hk) 0)
        (dirTest Ω (S.reflectTest f) (S.test_smooth hf) (S.test_compact hk) 1) := by
  let d := dirTest Ω (S.reflectTest f) (S.test_smooth hf) (S.test_compact hk)
  apply Lp.ext
  filter_upwards [S.velocity_ae hm (dirTest Ω f hf hk i),
    hm.quasiMeasurePreserving.ae (dir_ae (Ω := Ω) hf hk i),S.mix_ae i (d 0) (d 1),
    dir_ae (Ω := Ω) (S.test_smooth hf) (S.test_compact hk) 0,
    dir_ae (Ω := Ω) (S.test_smooth hf) (S.test_compact hk) 1] with x hx hy hm' h₀ h₁
  dsimp only [d] at hm'
  rw [hx,hy,hm',h₀,h₁,S.test_reverse_deriv hf]

theorem jet_mem (h : MapsTo S.act Ω Ω) (u : Jet Ω) (hu : u ∈ H1 Ω) :
    S.jet hm u ∈ H1 Ω := by
  intro f hf hk hs i
  have hh := hu (S.reflectTest f) (S.test_smooth hf) (S.test_compact hk) (S.test_support h hs)
  have h₀ := hh 0
  have h₁ := hh 1
  rw [show (0:Fin 2).succ = 1 from rfl] at h₀
  rw [show (1:Fin 2).succ = 2 from rfl] at h₁
  rw [S.jet_succ,S.jet_zero,mix,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    S.velocity_symmetric,S.velocity_symmetric,S.velocity_symmetric,S.test_velocity hm hf hk,
    S.dir_velocity hm hf hk,mix,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linear_combination S.L (unit i) 0 * h₀ + S.L (unit i) 1 * h₁

variable (h : MapsTo S.act Ω Ω)

def pullH1 : H1 Ω →L[ℝ] H1 Ω := (S.jet hm).restrict (S.jet_mem hm h)

theorem pull_value (u : H1 Ω) : (S.pullH1 hm h u).val 0 = S.velocity hm (u.val 0) := rfl

theorem pull_curl (u : H1 Ω) {w : Scalar Ω} (hw : IsCurl u w) :
    IsCurl (S.pullH1 hm h u) (S.scalar hm w) := by
  filter_upwards [S.jet_ae hm u.val 0,S.jet_ae hm u.val 1,S.scalar_ae hm w,
    hm.quasiMeasurePreserving.ae hw] with x h₀ h₁ hx hc
  change S.scalar hm w x =
    S.jet hm u.val (0:Fin 2).succ x 1 - S.jet hm u.val (1:Fin 2).succ x 0
  rw [h₀,h₁,hx,hc,S.curl_mix]

theorem normal_pair (u : H Ω) {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) :
    (∫ x in Ω, ⟪gradient q x,S.velocity hm u x⟫_ℝ) =
      ∫ x in Ω, ⟪gradient (q ∘ S.act) x,u x⟫_ℝ := by
  rw [← hm.integral_comp S.spatialMap.measurableEmbedding
    (fun x => ⟪gradient (q ∘ S.act) x,u x⟫_ℝ)]
  apply integral_congr_ae
  filter_upwards [S.velocity_ae hm u] with x hx
  rw [hx,S.pull_gradient hq,S.act_twice,S.self_adjoint]

theorem preserves_solenoidal {u : H Ω} (hu : u ∈ Solenoidal Ω) :
    S.velocity hm u ∈ Solenoidal Ω := by
  rw [mem_solenoidal_iff] at hu ⊢
  intro q hq hk
  rw [S.normal_pair hm _ hq]
  exact hu _ (hq.comp S.act_regular) (hk.comp_homeomorph S.spatialMap)


end Mirror
end SingleControl.Reflection
