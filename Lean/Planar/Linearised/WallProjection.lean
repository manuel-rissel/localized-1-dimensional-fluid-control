module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Physical
public import Boundary.ClassicalPoisson
public import Boundary.CurlBoundLimit

/-! # Leray projection and inverse curl in the bounded domain

A compactly supported scalar test identifies the pairing with its
rotated gradient. Strong approximation of the Dirichlet eigenfunctions
then yields every coefficient of the projected velocity. Completeness
among solenoidal fields gives the identity in physical L².
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff InnerProductSpace Topology
set_option maxHeartbeats 650000
variable {Ω Γ : Set Plane}
local notation "μΩ" => volume.restrict Ω

/-- The orthogonal projection onto the divergence-free, tangent fields. -/
def project (Ω : Set Plane) : H Ω →L[ℝ] H Ω :=
  (Solenoidal Ω).subtypeL.comp (Solenoidal Ω).orthogonalProjectionOnto

theorem project_mem (F : H Ω) : project Ω F ∈ Solenoidal Ω :=
  ((Solenoidal Ω).orthogonalProjectionOnto F).property

theorem project_inner (F : H Ω) (v : Solenoidal Ω) :
    ⟪v.val,project Ω F⟫_ℝ = ⟪v.val,F⟫_ℝ :=
  (Solenoidal Ω).inner_orthogonalProjectionOnto_eq_of_mem_left v F

theorem field_of_smooth (dom : Domain Ω Γ) (u : Plane → Plane) (hu : ContDiff ℝ ∞ u) :
    ∃ F : H Ω, ∀ᵐ x ∂μΩ, F x = WithLp.toLp 2 ![(u x).1,(u x).2] := by
  have hc := vectorEquiv.continuous.comp hu.continuous
  refine ⟨WallData.read dom hc,?_⟩
  filter_upwards [WallData.read_ae dom hc] with x hx
  rw [hx,Function.comp_apply,vectorEquiv_apply]
  ext i
  fin_cases i <;> simp [vector]

private theorem test_curl (u : Plane → Plane) (hu : ContDiff ℝ ∞ u)
    (F : H Ω) (hF : ∀ᵐ x ∂μΩ, F x = WithLp.toLp 2 ![(u x).1,(u x).2])
    (w : Scalar Ω) (hw : ⇑w =ᵐ[μΩ] planarCurl u) (v : TestSpace Ω) :
    ⟪v.val,w⟫_ℝ = -⟪turnField Ω (testGrad Ω v),F⟫_ℝ := by
  let q := representative Ω v
  obtain ⟨hq,hk,hs,hv⟩ := representative_represents v
  have hi {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (a : Plane) :
      Integrable (fun x => q x * fderiv ℝ f x a) μΩ :=
    (hq.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hk.mul_right
  have hj {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (a : Plane) :
      Integrable (fun x => fderiv ℝ q x a * f x) μΩ :=
    (((hq.continuous_fderiv (by simp)).clm_apply continuous_const).mul hf.continuous)
      |>.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ a).mul_right
  have he : ⟪v.val,w⟫_ℝ =
      ∫ x in Ω, q x * fderiv ℝ (fun y => (u y).2) x (1,0) -
        q x * fderiv ℝ (fun y => (u y).1) x (0,1) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw,hv] with x hx hy
    rw [Real.inner_apply,hx,← hy,← mul_sub]
    rfl
  rw [he,integral_sub (hi hu.snd (1,0)) (hi hu.fst (0,1)),
    interior_ibp hq hk hs hu.snd,interior_ibp hq hk hs hu.fst,
    neg_sub_neg,← neg_sub,← integral_sub (hj hu.snd (1,0)) (hj hu.fst (0,1)),L2.inner_def]
  congr 1
  have hg : ⇑(testGrad Ω v) =ᵐ[μΩ] gradient q := gradTest_ae Ω q hq hk
  apply integral_congr_ae
  filter_upwards [hF,turnField_ae (testGrad Ω v),hg] with x hx hy hz
  rw [hx,hy,hz]
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,turn_zero,turn_one,
    gradient_zero,gradient_one,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

/-- The actual Leray projection of an arbitrary smooth field, with
no boundary or divergence hypothesis on the field being projected. -/
theorem project_smooth (dom : Domain Ω Γ) (u : Plane → Plane) (hu : ContDiff ℝ ∞ u)
    (F : H Ω) (hF : ∀ᵐ x ∂μΩ, F x = WithLp.toLp 2 ![(u x).1,(u x).2])
    (w : Scalar Ω) (hw : ⇑w =ᵐ[μΩ] planarCurl u) :
    project Ω F = curlVelocity dom w := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  symm
  apply dom.curl_value m (project_mem F)
  intro i
  rw [project_inner]
  have he : ⟪m.e i,w⟫_ℝ = -⟪turnField Ω (m.G i),F⟫_ℝ := by
    obtain ⟨q,hq,hd⟩ := (m.weak i).graph
    exact tendsto_nhds_unique (hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)))
      ((((turnField Ω).continuous.tendsto _).comp hd).inner (𝕜 := ℝ)
        (tendsto_const_nhds (x := F)) |>.neg |>.congr
        (fun n => (test_curl u hu F hF w hw (q n)).symm))
  have hg : m.G i = Real.sqrt (m.l i) • (m.grad i).val := by
    change _ = Real.sqrt (m.l i) • ((Real.sqrt (m.l i))⁻¹ • m.G i)
    rw [smul_inv_smul₀ (Real.sqrt_pos_of_pos (m.pos i)).ne']
  rw [he,hg,map_smul,real_inner_smul_left,neg_mul]
  rfl

end Planar.Linearised.Wall
