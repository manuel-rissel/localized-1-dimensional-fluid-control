module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof

/-! # The two transport pairings and diffusion in a moving vorticity test -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable (dom : Domain Ω Γ)
local notation "μ" => volume.restrict Ω

/-- The multiplication term in the linearization at a test vorticity.
The input is a vorticity and the velocity is obtained by inverse curl. -/
def coupling (q : TestSpace Ω) : Scalar Ω →L[ℝ] Scalar Ω :=
  (Tests.correction_operator dom (representative_represents q).1).choose

theorem coupling_ae (q : TestSpace Ω) (z : Scalar Ω) :
    ⇑(coupling dom q z) =ᵐ[μ] fun x => fderiv ℝ (representative Ω q) x
      (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective z) x)) :=
  (Tests.correction_operator dom (representative_represents q).1).choose_spec z

theorem coupling_velocity (q : TestSpace Ω) (u : X Ω) :
    ⇑(coupling dom q (curl Ω u)) =ᵐ[μ] fun x =>
      fderiv ℝ (representative Ω q) x (vectorEquiv.symm (val Ω u x)) := by
  simpa only [reconstruction_curl] using coupling_ae dom q (curl Ω u)

theorem grad_ae (q : TestSpace Ω) :
    ⇑(testGrad Ω q) =ᵐ[μ] Spatial.gradient (representative Ω q) :=
  gradTest_ae Ω _ (representative_represents q).1 (representative_represents q).2.1

theorem grad_dot (r : Plane → ℝ) (x : Plane) (v : Vec) :
    ⟪Spatial.gradient r x, v⟫_ℝ = fderiv ℝ r x (vectorEquiv.symm v) := by
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates]
  simp [PiLp.inner_apply, Fin.sum_univ_two, vectorEquiv_symm_apply]

theorem test_advection (q : TestSpace Ω) (u : X Ω) {z : Scalar Ω} {G : H Ω}
    (hz : DirichletGraph z G) :
    ⟪testGrad Ω q, advect u z⟫_ℝ = ⟪z, coupling dom q (curl Ω u)⟫_ℝ := by
  obtain ⟨_,⟨l⟩⟩ := dom.velocity_interpolation
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [grad_ae q,advect_ae l u hz,coupling_velocity dom q u] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,real_inner_smul_right,grad_dot,Real.inner_apply,mul_comm]

theorem advection_error (q : TestSpace Ω) (u : X Ω) {G : H Ω}
    (hu : DirichletGraph (curl Ω u) G) :
    ⟪G-testGrad Ω q,advect u (curl Ω u)⟫_ℝ =
      -⟪curl Ω u-q.val,coupling dom q (curl Ω u)⟫_ℝ := by
  have hv := test_advection dom q u (Seed.graph q)
  rw [dom.advect_cancel u (Seed.graph q)] at hv
  rw [inner_sub_left,dom.advect_cancel u hu,test_advection dom q u hu,inner_sub_left,
    ← hv,sub_zero,zero_sub]

/-- Every graph gradient can test the curl of a strong velocity. -/
theorem graph_curl {z : Scalar Ω} {G : H Ω} (hz : DirichletGraph z G) (v : X Ω) :
    ⟪G, turnField Ω (val Ω v)⟫_ℝ = ⟪z,curl Ω v⟫_ℝ := by
  obtain ⟨q,hq,hd⟩ := hz
  refine tendsto_nhds_unique (hd.inner (𝕜 := ℝ) tendsto_const_nhds)
    ((hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := curl Ω v))).congr (fun n => ?_))
  have he := curl_force _ ((curl_agrees v _).mpr rfl) (q n)
  apply neg_injective
  refine he.symm.trans ?_
  rw [forcePair,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [grad_ae (q n),turnField_ae (val Ω v)] with y hy hv
  change ⟪val Ω v y, turn _⟫_ℝ = -⟪testGrad Ω (q n) y, turnField Ω (val Ω v) y⟫_ℝ
  rw [hy,hv,inner_turn,real_inner_comm]

theorem divergence_gradient {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) :
    divergence (Spatial.gradient q) = planarLap q := by
  funext x
  have h₂ := (hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd : fderiv ℝ (Spatial.gradient q) x = gradMap.comp (fderiv ℝ (fderiv ℝ q) x) :=
    (gradMap.hasFDerivAt.comp x h₂.hasFDerivAt).fderiv
  simp [divergence,hd,Fin.sum_univ_two,axis,planarLap]

def lap (q : TestSpace Ω) : Scalar Ω :=
  let h := representative_represents q
  ((planarLap_smooth h.1).continuous.memLp_of_hasCompactSupport (p := 2)
    (h.2.1.of_isClosed_subset (isClosed_tsupport _) (planarLap_support _))).toLp _

theorem lap_ae (q : TestSpace Ω) :
    ⇑(lap q) =ᵐ[μ] planarLap (representative Ω q) := by
  unfold lap
  exact MemLp.coeFn_toLp (f := planarLap (representative Ω q)) _

theorem lap_pairing (q : TestSpace Ω) {z : Scalar Ω} {G : H Ω}
    (hz : DirichletGraph z G) :
    ⟪G,testGrad Ω q⟫_ℝ = -⟪z, lap q⟫_ℝ := by
  have h := representative_represents q
  have he := hz.zeroTrace _ (smooth_gradient h.1) (compact_gradient h.2.1)
  rw [divergence_gradient h.1] at he
  rw [real_inner_comm,L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (he.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [grad_ae q] with x hx using by rw [hx]
  · apply integral_congr_ae
    filter_upwards [lap_ae q] with x hx using by rw [hx,Real.inner_apply,mul_comm]

end Planar.Interior.Passage
