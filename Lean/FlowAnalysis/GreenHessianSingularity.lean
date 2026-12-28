module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenPotentialAnalytic

@[expose] public section

/-!
# From a scalar logarithmic expansion to the genuine Hessian contradiction

The hypotheses concern a scalar potential, its scalar Poisson equation,
and a C2 scalar remainder.  Every derivative in the conclusion is the
actual Fréchet derivative.  The proof differentiates the local expansion,
derives continuity of the Hessian remainder, and uses the already proved
inverse-square divergence along a perpendicular ray.

The local singularity argument takes the scalar potential and its
logarithmic expansion as hypotheses. The periodic Green potential is
constructed in the periodic logarithmic-potential modules.
-/

noncomputable section

namespace FlowAnalysis.GreenHessianSingularity

open Set Filter
open scoped Topology
open Periodization PuncturedLattice PlanarHarmonic GreenPotentialAnalytic

theorem hessianColumn_eq_iterated {G : Plane → ℝ} {p : Plane}
    (hG : ContDiffAt ℝ 2 G p) (e : Plane) :
    hessianColumn G p e =
      (iteratedFDeriv ℝ 2 G p ![(1, 0), e],
        iteratedFDeriv ℝ 2 G p ![(0, 1), e]) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp [hessianColumn, fderiv_clm_apply hd (differentiableAt_const e),
    iteratedFDeriv_two_apply]

theorem hessianColumn_congr_germ {G H : Plane → ℝ} {p : Plane}
    (h : G =ᶠ[𝓝 p] H) (e : Plane) : hessianColumn G p e = hessianColumn H p e := by
  have hd : (fun q => fderiv ℝ G q e) =ᶠ[𝓝 p] (fun q => fderiv ℝ H q e) :=
    h.fderiv.mono (fun q hq => congrArg (fun A : Plane →L[ℝ] ℝ => A e) hq)
  exact Prod.ext (congrArg (fun A : Plane →L[ℝ] ℝ => A (1, 0)) hd.fderiv_eq)
    (congrArg (fun A : Plane →L[ℝ] ℝ => A (0, 1)) hd.fderiv_eq)

theorem hessianColumn_add {G H : Plane → ℝ} {p : Plane}
    (hG : ContDiffAt ℝ 2 G p) (hH : ContDiffAt ℝ 2 H p) (e : Plane) :
    hessianColumn (fun q => G q + H q) p e =
      hessianColumn G p e + hessianColumn H p e := by
  rw [hessianColumn_eq_iterated (hG.add hH), hessianColumn_eq_iterated hG,
    hessianColumn_eq_iterated hH]
  simp only [← Pi.add_def, iteratedFDeriv_add_apply hG hH, add_apply, Prod.mk_add_mk]

theorem hessianColumn_const_smul {G : Plane → ℝ} {p : Plane}
    (hG : ContDiffAt ℝ 2 G p) (a : ℝ) (e : Plane) :
    hessianColumn (fun q => a • G q) p e = a • hessianColumn G p e := by
  rw [hessianColumn_eq_iterated (hG.const_smul a), hessianColumn_eq_iterated hG]
  simp only [iteratedFDeriv_const_smul_apply' hG,
    smul_apply, Prod.smul_mk]

theorem hessianColumn_continuousAt {R : Plane → ℝ} {p : Plane}
    (hR : ContDiffAt ℝ 2 R p) (e : Plane) :
    ContinuousAt (fun q => hessianColumn R q e) p := by
  have hfirst : ContDiffAt ℝ 1 (fun q => fderiv ℝ R q e) p :=
    (hR.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hsecond := (hfirst.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact (hsecond.clm_apply continuousAt_const).prodMk
    (hsecond.clm_apply continuousAt_const)

theorem logRadius_contDiffAt {p : Plane} (hp : p ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n GreenLogarithm.logRadius p := by
  have hs : ContDiffAt ℝ n GreenLogarithm.squareRadius p :=
    (contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)
  exact contDiffAt_const.mul (hs.log (GreenLogarithm.squareRadius_pos hp).ne')

/-- A local scalar identity on a punctured ball determines the genuine
Hessian at every point of that ball. -/
theorem hessianColumn_of_log_expansion {G R : Plane → ℝ} {a r : ℝ}
    (hmodel : ∀ q ∈ Metric.ball (0 : Plane) r, q ≠ 0 →
      G q = a • GreenLogarithm.logRadius q + R q)
    {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) r) (hp0 : p ≠ 0)
    (hR : ContDiffAt ℝ 2 R p) (e : Plane) :
    hessianColumn G p e =
      a • GreenLogarithm.hessianColumn p e + hessianColumn R p e := by
  have heq : G =ᶠ[𝓝 p] (fun q => a • GreenLogarithm.logRadius q + R q) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp,
      isOpen_compl_singleton.mem_nhds hp0] with q hq hq0
    exact hmodel q hq hq0
  rw [hessianColumn_congr_germ heq e,
    hessianColumn_add ((logRadius_contDiffAt hp0 2).const_smul a) hR,
    hessianColumn_const_smul (logRadius_contDiffAt hp0 2)]
  rfl

/-- Only C2 regularity at the pole is needed for the scalar remainder.
Its neighborhood of C2 regularity is obtained from that premise. -/
theorem hessianColumn_eventually_log_model {G R : Plane → ℝ} {a r : ℝ}
    (hr : 0 < r) (hR : ContDiffAt ℝ 2 R (0 : Plane))
    (hmodel : ∀ p ∈ Metric.ball (0 : Plane) r, p ≠ 0 →
      G p = a • GreenLogarithm.logRadius p + R p) (e : Plane) :
    ∀ᶠ p in 𝓝[≠] (0 : Plane), hessianColumn G p e =
      a • GreenLogarithm.hessianColumn p e + hessianColumn R p e := by
  have hb : Metric.ball (0 : Plane) r ∈ 𝓝[≠] (0 : Plane) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Plane) hr)
  have hreg : ∀ᶠ p in 𝓝[≠] (0 : Plane), ContDiffAt ℝ 2 R p :=
    (hR.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hb, hreg, self_mem_nhdsWithin] with p hp hRp hp0
  exact hessianColumn_of_log_expansion hmodel hp hp0 hRp e

theorem hessianColumn_not_constant_near_pole {G R : Plane → ℝ} {a r : ℝ}
    (ha : a ≠ 0) (hr : 0 < r) (hR : ContDiffAt ℝ 2 R (0 : Plane))
    (hmodel : ∀ p ∈ Metric.ball (0 : Plane) r, p ≠ 0 →
      G p = a • GreenLogarithm.logRadius p + R p) {e : Plane} (he : e ≠ 0) :
    ¬ ∃ v : Plane, ∀ᶠ p in 𝓝[≠] (0 : Plane), hessianColumn G p e = v := by
  rintro ⟨v, hv⟩
  apply GreenLogarithm.not_constant_with_continuous_remainder he ha
    (hessianColumn_continuousAt hR e)
  refine ⟨v, ?_⟩
  filter_upwards [hessianColumn_eventually_log_model hr hR hmodel e, hv] with p hp hpv
  exact hp.symm.trans hpv

/-- The full analytic continuation contradiction for a scalar periodic
Green candidate.  Neither analyticity of its Hessian, connectedness of
the punctured domain, nor continuity of a vector Hessian remainder is
assumed: all three have been proved from the displayed scalar inputs. -/
theorem exists_zero_mean_test_detecting_actual_hessian
    {L : ℝ} (hL : 0 < L) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOoff : O ⊆ offPoles L 0)
    {G : Plane → ℝ} (hG : ContDiffOn ℝ 2 G (offPoles L 0)) (c : ℝ)
    (hpoisson : ∀ p ∈ offPoles L 0, coordinateLaplacian G p = c)
    {R : Plane → ℝ} (hR : ContDiffAt ℝ 2 R (0 : Plane))
    {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (hmodel : ∀ p ∈ Metric.ball (0 : Plane) r, p ≠ 0 →
      G p = a • GreenLogarithm.logRadius p + R p) {e : Plane} (he : e ≠ 0) :
    ∃ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ ∧ (∫ p, φ p) = 0 ∧
      ((∫ p, φ p * (hessianColumn G p e).1) ≠ 0 ∨
        (∫ p, φ p * (hessianColumn G p e).2) ≠ 0) := by
  by_contra! hann
  obtain ⟨v, hv⟩ := hessianColumn_constant_of_zero_mean_annihilator hL.ne' 0
    hO hne hOoff hG c hpoisson e
    (fun φ hφ hz => (hann φ hφ hz).1) (fun φ hφ hz => (hann φ hφ hz).2)
  apply hessianColumn_not_constant_near_pole ha hr hR hmodel he
  refine ⟨v, ?_⟩
  filter_upwards [punctured_nhds_mem_offPoles hL (0 : Plane)] with p hp
  exact hv p hp

end FlowAnalysis.GreenHessianSingularity
