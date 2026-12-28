module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallContinuation
public import Planar.InteriorProof.Stress
public import Boundary.Torsion
public import FlowAnalysis.CompactLaplacianIntegration

/-!
# Interior potentials and compact tests

Uniqueness of the smooth Dirichlet problem identifies the reconstruction
of the Laplacian. Two integrations by parts then identify the radial term
in each of the four moment tests.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.PlanarHarmonic (coordinateLaplacian coordinateLaplacian_eq_directional)
open FlowAnalysis.CompactLaplacianIntegration (coordinateLaplacian_contDiff integral_mul_coordinateLaplacian)
open scoped Topology ContDiff

variable {Ω Γ : Set (ℝ × ℝ)}

theorem coordinate_eq_planarLap (v : Plane → ℝ) : coordinateLaplacian v = planarLap v := by
  funext x
  simp [coordinateLaplacian,iteratedFDeriv_two_apply,planarLap]

theorem planarLap_smooth {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (planarLap v) := by
  rw [← coordinate_eq_planarLap]
  exact coordinateLaplacian_contDiff hv

theorem planarLap_support (v : Plane → ℝ) : tsupport (planarLap v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h
  exact hx (by simp [planarLap,h])

theorem laplace_reconstruction (dom : Domain Ω Γ) {z : Scalar Ω} {v : Plane → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ frontier Ω, v x = 0)
    (hz : ⇑z =ᵐ[volume.restrict Ω] planarLap v) :
    ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω] turn ∘ gradient v := by
  obtain ⟨s,hs,hs₀,hl,he⟩ := dom.smooth_stream (planarLap_smooth hv) hz
  obtain ⟨u,hu,hw₀,hlu,_⟩ := dom.torsion
  have hd : ContDiff ℝ ∞ (s-v) := hs.sub hv

  have heq : EqOn s v Ω := by
    intro x hx
    by_contra h
    have hn : (s - v) x ≠ 0 := sub_ne_zero.mpr h
    let a := u x / (s - v) x
    have hm : 0 < (u - a • (s-v)) x := by
      have ha : ContDiff ℝ ∞ (a • (s-v)) := hd.const_smul a
      apply strict_min dom.isOpen dom.bounded (u := u - a • (s-v)) (hu.sub ha) _ _ x hx
      · intro y hy
        simp [hs₀ y hy,hw y hy,hw₀ y hy]
      · intro y hy
        have hscl : planarLap (a • (s-v)) y = a * planarLap (s-v) y := by
          have h₁ : fderiv ℝ (a • (s-v)) = a • fderiv ℝ (s-v) :=
            funext fun w => fderiv_const_smul (hd.differentiable (by simp) w) a
          have h₂ := (hd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
          simp only [planarLap,h₁,fderiv_const_smul h₂,smul_apply,
            smul_eq_mul,mul_add]
        rw [lap_difference hu ha,hlu y hy,hscl,lap_difference hs hv,
          show planarLap s y = planarLap v y from hl y hy]
        norm_num
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hm
    change 0 < u x - (u x / (s-v) x) * (s-v) x at hm
    simp only [div_mul_cancel₀ _ hn,sub_self,lt_self_iff_false] at hm
  refine he.trans ?_
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  have h : s =ᶠ[𝓝 x] v := by filter_upwards [dom.isOpen.mem_nhds hx] with y hy using heq hy
  simp [Spatial.gradient,h.fderiv_eq]

theorem coordinate_four (p : Four) (x : Plane) :
    coordinateLaplacian p.eval x = 4 * p.radial := by
  rw [coordinateLaplacian_eq_directional _ _ (p.smooth_eval.of_le (by simp) |>.contDiffAt)]
  simp only [Four.derivative,Four.rigid,mul_one,mul_zero,zero_sub,sub_zero,neg_neg]
  have hx := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul
    (2*p.radial)).const_add p.first).fderiv
  have hy := (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul
    (2*p.radial)).const_add p.second).fderiv
  simp only [hx,hy]
  simp
  ring

theorem integral_four_lap (p : Four) {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    (∫ x, p.eval x * planarLap v x) = 4 * p.radial * ∫ x, v x := by
  rw [← coordinate_eq_planarLap,integral_mul_coordinateLaplacian _ _ p.smooth_eval hv hc]
  simp_rw [coordinate_four,integral_const_mul]

end Planar.Interior
