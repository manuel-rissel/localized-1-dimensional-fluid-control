module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Classical
public import Planar.Linearised.Torus.ReconstructionMixed
public import Planar.Linearised.Torus.VelocityInputs
public import Planar.Linearised.Polarization

/-! # The projected velocity equation for the moving periodic background

The mixed stress is evaluated before projection. Its curl is the sum
of the two scalar terms in (4.4). Inverse curl recovers the projected
field with its physical normalization. This identifies the velocity
derivative of the same evolution as in the Duhamel formula.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open GlobalVectorCalculus (planarCurl)
open PhysicalStress (stressDivergence mixedStress)
open Planar.Extras.TorusCurl (K)
open ForceProjection (project)
open RealSmoothSobolev (ofSmooth)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
variable {w : Scalar} {g : C(Time S,Scalar)}
local notation "I" => Time S
set_option maxHeartbeats 850000

def linearTerm (hw : SmoothScalar w) (hg : SmoothSource g) (s t : I) : Scalar :=
  (perturbation A.path).op t (A.solution w g (s,t)) +
    scalar 2 (A.advection 2 t (A.orbit hw hg s 3 t))

theorem scalar_rate (hw : SmoothScalar w) (hg : SmoothSource g) (s t : I) :
    HasDerivWithinAt (fun r => A.solution w g (s,A.flow.transport.clip r))
      (g t - A.linearTerm hw hg s t) (Icc 0 S) t := by
  have hd := A.solution_derivative 2 (hw.regular 2) (hg.hs A.flow.time 2)
    (hw.regular 3) (hg.hs A.flow.time 3) s t
  rw [linearTerm,orbit,Kernel.clip_eq,← sub_sub]
  exact hd

theorem projected_rate (hw : SmoothScalar w) (hg : SmoothSource g) (s t : I)
    (f : C(Torus,ℝ)) (k : C(Torus,Plane)) (hk : IsSmooth k)
    (he : f.toLp 2 haar ℝ = A.solution w g (s,t))
    (hr : ∀ i, ∀ᵐ q ∂haar, (K (encode (f.toLp 2 haar ℝ)) i q).re = component (k q) i)
    (hd : ∀ x, divergence (lift k) x = 0)
    (hc : planarCurl (lift k) = scalarLift f) :
    project (toL2 (mixedField (Y t) k (A.path.slice t) hk)) =
      K (encode (A.linearTerm hw hg s t)) := by
  obtain ⟨v,hv⟩ := A.orbit_field hw hg s t
  have hf : readScalar (ofSmooth 2 v) = f := by
    have hu := readScalar_ae (ofSmooth 2 v)
    rw [hv,A.orbit_scalar,Kernel.clip_eq,← he] at hu
    rw [hv]
    exact DFunLike.coe_injective (eq_of_haar (readScalar _).continuous f.continuous
      (hu.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar f)))
  apply projected_mixed_eq_K (Y t) k (A.path.slice t) hk (A.div _ t.property) hd
  have hstress := (stress_curl_polarization (A.path.slice t) hk (A.div _ t.property) hd).2.2
  rw [hc] at hstress
  have ha := A.advection_ae 2 t v
  rw [hf,hv] at ha
  unfold linearTerm
  rw [← he,hstress]
  filter_upwards [Lp.coeFn_add ((perturbation A.path).op t (f.toLp 2 haar ℝ))
    (scalar 2 (A.advection 2 t (A.orbit hw hg s 3 t))),ha,
    perturbation_ae A.path t (f.toLp 2 haar ℝ),hr 0,hr 1] with q hq hq' hp h0 h1
  have hrep : toTorus (representative q) = q := by
    funext i
    fin_cases i <;> exact Quotient.out_eq _
  rw [hq,Pi.add_apply,hq',hp,Fin.sum_univ_two,h0,h1,add_comm]
  simp only [Pi.add_apply,LinearizedVorticity.scalarTransport,lift,hrep]
  exact congrArg (_ + ·) (PhysicalStress.clm_apply_coordinates
    (fderiv ℝ (planarCurl (lift (Y t))) (representative q)) (k q)).symm

/-- Smooth curl data and a smooth curl source give the projected equation
for the velocity, with zero mean and the original H¹ solution at each time. -/
theorem momentum (u : H1.State) (G : C(I,H1.State))
    (hw : SmoothScalar (H1.curl u)) (hg : SmoothSource (H1.source G)) (s : I) :
    ∃ (k : ℝ → C(Torus,Plane)) (hk : SmoothPath S k),
      (∀ t : I, toL2 (k t) = H1.field (H1.solution A.flow A.path u G (s,t))) ∧
      (∀ t : I, mean (toL2 (k t)) = 0 ∧ ∀ x, divergence (lift (k t)) x = 0) ∧
      ∀ t : I, HasDerivWithinAt (fun r => toL2 (k r))
        (H1.field (G t) - project (toL2 (mixedField (Y t) (k t)
          (A.path.slice t) (hk.slice t)))) (Icc 0 S) t := by
  obtain ⟨f,he,hf⟩ := A.solution_smooth hw hg s
  obtain ⟨k,hk,hr⟩ := velocity_smooth A.flow.time f hf
  have hs (t : I) : ContDiff ℝ ∞ (scalarLift (f t)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hh (t : I) := velocity_hodge (f t) (hs t) (k t) (hr t t.property)
  have hc (t : I) : planarCurl (lift (k t)) = scalarLift (f t) := by
    have hm : average ((f t).toLp 2 haar ℝ) = 0 := by
      rw [he]
      exact H1.run_average A.flow A.path u G s t
    rw [average_eq,integral_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar (f t))] at hm
    funext x
    rw [(hh t).2.2.2,hm,sub_zero]
  have hk' (t : I) :
      toL2 (k t) = K (encode (A.solution (H1.curl u) (H1.source G) (s,t))) := by
    rw [(hh t).1,he]
  refine ⟨k,hk,fun t => (hk' t).trans (H1.field_solution A.flow A.path u G s t).symm,
    fun t => ⟨(hh t).2.1,(hh t).2.2.1⟩,?_⟩
  intro t
  have hm := A.projected_rate hw hg s t (f t) (k t) (hk.slice t) (he t)
    (hr t t.property) (hh t).2.2.1 (hc t)
  let L := K.comp encode
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (A.scalar_rate hw hg s t)
  rw [L.map_sub] at hd
  rw [H1.field_eq,hm]
  refine hd.congr ?_ ?_
  · intro r h
    simp only [Function.comp_def,Kernel.clip,projIcc_of_mem A.flow.time h]
    exact hk' ⟨r,h⟩
  · rw [Function.comp_apply,Kernel.clip_eq]
    exact hk' t

end Planar.Linearised.Periodic.Operators
