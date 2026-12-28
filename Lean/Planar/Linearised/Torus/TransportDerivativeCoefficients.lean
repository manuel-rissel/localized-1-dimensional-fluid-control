module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.TransportDerivativeBilinear
public import Planar.Linearised.Torus.Biot

/-! # The two smooth coefficients of the Eulerian equation

For directional transport in unit coordinates use Y(2πx)/(2π).
For the vorticity correction one differentiates curl Y(2πx)/(2π)
in the direction of the unscaled reconstructed velocity.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
set_option maxHeartbeats 800000

def background (t : I) : SmoothField :=
  ⟨(A.reference t).value, (A.reference t).smooth, (A.reference t).periodic⟩

def rotation (t : I) : SmoothField where
  val := fun x => (period⁻¹ * planarCurl (lift (Y t)) (period • x), 0)
  property := by
    constructor
    · exact (contDiff_const.mul ((planarCurl_contDiff (A.path.slice t)).comp
        ((contDiff_const (c := period)).fun_smul contDiff_id))).prodMk contDiff_const
    · intro x k
      dsimp only
      rw [smul_add, PeriodGeometry.smul_shift,
        curl_descends (Y t) (PeriodGeometry.toTorus_shift period _ _)]

private theorem parameter_derivative (f : ℝ → Plane → ℝ)
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ univ)) (d : Plane) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (f p.1) p.2 d) (Icc 0 S ×ˢ univ) := by
  have hf : ContDiffOn ℝ ∞ (Function.uncurry (fun p : ℝ × Plane => f p.1))
      ((Icc 0 S ×ˢ univ) ×ˢ univ) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn (fun p hp => ⟨hp.1.1,hp.2⟩)
  intro p hp
  have hd := (hf (p,p.2) ⟨hp,mem_univ _⟩).fderivWithin_apply
    (g := Prod.snd) (k := fun _ => d) (m := ∞)
    contDiffWithinAt_snd contDiffWithinAt_const uniqueDiffOn_univ
    (by simp) hp (fun _ _ => mem_univ _)
  simpa only [fderivWithin_univ] using hd

theorem curl_path (h : SmoothPath S Y) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => planarCurl (lift (Y p.1)) p.2) (Icc 0 S ×ˢ univ) :=
  (parameter_derivative (fun t x => (lift (Y t) x).2) h.snd (1,0)).sub
    (parameter_derivative (fun t x => (lift (Y t) x).1) h.fst (0,1))

theorem rotation_derivative (t : I) (x z : Plane) :
    fderiv ℝ (A.rotation t).val x z =
      (fderiv ℝ (planarCurl (lift (Y t))) (period • x) z, 0) := by
  have hd := ((planarCurl_contDiff (A.path.slice t)).differentiable (by simp) (period • x)).hasFDerivAt
  have he := ((hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul period)).const_mul
    period⁻¹).prodMk (hasFDerivAt_const (0:ℝ) x)
  refine (congrArg (fun T : Plane →L[ℝ] Plane => T z) he.fderiv).trans ?_
  change (period⁻¹ • fderiv ℝ (planarCurl (lift (Y t))) (period • x) (period • z), (0:ℝ)) = _
  rw [map_smul, inv_smul_smul₀ period_pos.ne']

private theorem directions (L : Plane →L[ℝ] ℝ) (z : Plane) :
    L z = z.1 * L (direction 0) + z.2 * L (direction 1) := by
  have he : z.1 • direction 0 + z.2 • direction 1 = z := by
    ext <;> simp [direction]
  exact (congrArg L he.symm).trans (by rw [map_add, map_smul, map_smul]; rfl)

theorem advection_product (m : ℕ) (t : I) (v : Space (m+1)) :
    A.advection m t v =
      (Convection.left m).choose (ofSmooth (m+2) (A.background t)) v := by
  refine (ofSmooth_dense _).induction_on v ?_ ?_
  · exact isClosed_eq (A.advection m t).continuous
      ((Convection.left m).choose (ofSmooth (m+2) (A.background t))).continuous
  · intro w
    rw [advection, FlowSobolevGenerator.generator_ofSmooth, (Convection.left m).choose_spec]
    rfl

theorem multiplier_product (m : ℕ) (t : I) (v : Space m) :
    (multiplier A.path m).op t v =
      (Convection.right m).choose v (ofSmooth (m+3) (A.rotation t)) := by
  refine (ofSmooth_dense _).induction_on v ?_ ?_
  · exact isClosed_eq ((multiplier A.path m).op t).continuous
      ((Convection.right m).choose.continuous.clm_apply continuous_const)
  · intro w
    obtain ⟨u,hu,he⟩ := multiplier_smooth A.path m t w
    rw [hu, (Convection.right m).choose_spec]
    apply congrArg (ofSmooth m)
    apply Subtype.ext
    funext x
    rw [he, Convection.action_apply, A.rotation_derivative, curlGradient_lift, curlGradient_lift,
      directions _ (w.val x)]

end Planar.Linearised.Periodic.Operators
