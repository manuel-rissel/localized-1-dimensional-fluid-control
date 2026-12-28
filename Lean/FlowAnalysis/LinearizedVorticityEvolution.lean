module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedVorticity
public import FlowAnalysis.SmoothSobolevFamily
public import FlowAnalysis.CanonicalLinearizedProjection

@[expose] public section

/-!
# Vorticity of actual smooth Euler evolutions

Mixed time--space differentiation is established from the symmetry of the
actual second Frechet derivative.  Consequently the curl has an actual
time derivative, not a formal time-derivative symbol.  Taking the curl of
either the pressure equation or the canonical projected equation gives
the complete linearized vorticity equation.

The final bridge starts with an actual H^m derivative equation and uses
the proved injectivity of smooth periodic physical representatives.  All
results here are implications about an explicitly supplied smooth family;
they do not assert existence of a homogeneous linearized Euler evolution.
-/

noncomputable section

namespace FlowAnalysis.LinearizedVorticityEvolution

open Set PhysicalStress PeriodicStationarity GlobalVectorCalculus
open GlobalBackgroundEvolution Periodization CoreTransportSobolev
open PlanarSpacetimeCommutator LinearizedVorticity

abbrev Plane := ℝ × ℝ
abbrev SpaceTime := ℝ × Plane

/-- A genuine directional derivative on space--time. -/
def jointDirectional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (d : SpaceTime) (q : SpaceTime) : E :=
  fderiv ℝ F q d

theorem jointDirectional_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (d : SpaceTime) :
    ContDiff ℝ (⊤ : ℕ∞) (jointDirectional F d) :=
  (ContinuousLinearMap.apply ℝ E d).contDiff.comp (hF.fderiv_right (by simp))

/-- This is Schwarz symmetry for actual vector-valued second derivatives. -/
theorem jointDirectional_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (a b q : SpaceTime) :
    fderiv ℝ (jointDirectional F a) q b =
      fderiv ℝ (jointDirectional F b) q a := by
  have h₂ : ContDiffAt ℝ 2 F q := (contDiff_infty.mp hF 2).contDiffAt
  have hD := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hs := h₂.isSymmSndFDerivAt (by norm_num) b a
  change fderiv ℝ (fun y => fderiv ℝ F y a) q b =
    fderiv ℝ (fun y => fderiv ℝ F y b) q a
  simpa only [fderiv_clm_apply hD (differentiableAt_const a),
    fderiv_clm_apply hD (differentiableAt_const b), add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add] using hs

theorem jointCurl_contDiff {F : SpaceTime → Plane}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (curl F) :=
  (jointDirectional_contDiff hF firstDirection).snd.sub
    (jointDirectional_contDiff hF secondDirection).fst

/-- Curl commutes with differentiation in every fixed space--time direction. -/
theorem fderiv_jointCurl {F : SpaceTime → Plane}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (d q : SpaceTime) :
    fderiv ℝ (curl F) q d = curl (jointDirectional F d) q := by
  have h₁ := (jointDirectional_contDiff hF firstDirection).differentiable (by simp) q
  have h₂ := (jointDirectional_contDiff hF secondDirection).differentiable (by simp) q
  change fderiv ℝ (fun a => (jointDirectional F firstDirection a).2 -
    (jointDirectional F secondDirection a).1) q d = _
  rw [fderiv_fun_sub h₁.snd h₂.fst]
  simp only [sub_apply, fderiv.snd h₁, fderiv.fst h₂,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst']
  rw [jointDirectional_commute hF firstDirection d,
    jointDirectional_commute hF secondDirection d]
  rfl

/-- The scalar vorticity is calculated from the actual spatial slices. -/
def vorticity (w : ℝ → Plane → Plane) (t : ℝ) (p : Plane) : ℝ :=
  planarCurl (w t) p

theorem vorticity_joint_contDiff (w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (vorticity w)) := by
  have he : Function.uncurry (vorticity w) = curl (Function.uncurry w) := by
    funext q
    exact (curl_eq_slice (Function.uncurry w) (hw.differentiable (by simp) q)).symm
  rw [he]
  exact jointCurl_contDiff hw

/-- Taking a physical curl and taking an actual time derivative commute. -/
theorem vorticity_hasDerivAt (w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w)) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => vorticity w s p) (planarCurl (timeDerivative w t) p) t := by
  have hd := ((jointCurl_contDiff hw).differentiable (by simp) (t, p)).hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
  have he : (fun s => vorticity w s p) = fun s => curl (Function.uncurry w) (s, p) := by
    funext s
    exact (curl_eq_slice (Function.uncurry w) (hw.differentiable (by simp) (s, p))).symm
  rw [he]
  have ht := curl_eq_slice (jointDirectional (Function.uncurry w) timeDirection)
    ((jointDirectional_contDiff hw timeDirection).differentiable (by simp) (t, p))
  change HasDerivAt (fun s => curl (Function.uncurry w) (s, p))
    (fderiv ℝ (curl (Function.uncurry w)) (t, p) timeDirection) t at hd
  rw [fderiv_jointCurl hw timeDirection, ht] at hd
  exact hd

theorem vorticity_deriv (w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w)) (t : ℝ) (p : Plane) :
    deriv (fun s => vorticity w s p) t = planarCurl (timeDerivative w t) p :=
  (vorticity_hasDerivAt w hw t p).deriv

/-- Curl of the pressure equation is the full, coupled vorticity equation. -/
theorem vorticity_equation_of_pressure (U w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (pressure : ℝ → Plane → ℝ) (hp : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (pressure t))
    (g : ℝ → Plane → Plane)
    (hUd : ∀ t x, divergence (U t) x = 0)
    (hwd : ∀ t x, divergence (w t) x = 0)
    (heq : ∀ t x, timeDerivative w t x + physicalMixed (U t) (w t) x +
      planarGradient (pressure t) x = g t x) (t : ℝ) (p : Plane) :
    deriv (fun s => vorticity w s p) t +
      scalarTransport (U t) (vorticity w t) p +
      scalarTransport (w t) (planarCurl (U t)) p = planarCurl (g t) p := by
  have hs := slice_contDiff w hw t
  have hdt := timeDerivative_contDiff w hw t
  have hm := physicalMixed_contDiff (hU t) hs
  have he : (fun x => timeDerivative w t x + physicalMixed (U t) (w t) x +
      planarGradient (pressure t) x) = g t := funext (heq t)
  have hc := congrArg (fun F : Plane → Plane => planarCurl F p) he
  rw [planarCurl_add (hdt.add hm) (planarGradient_contDiff (hp t)),
    planarCurl_add hdt hm, planarCurl_gradient (hp t),
    planarCurl_physicalMixed_of_solenoidal (hU t) hs (hUd t) (hwd t), add_zero] at hc
  rw [vorticity_deriv w hw]
  change _ + _ + _ = _
  unfold vorticity
  simpa only [add_assoc] using hc

/-- The same identity for the canonical projected equation, with no pressure input. -/
theorem vorticity_equation_of_projected (U w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hUp : ∀ t x n, U t (x + shift 1 n) = U t x)
    (hwp : ∀ t x n, w t (x + shift 1 n) = w t x)
    (g : ℝ → Plane → Plane)
    (hUd : ∀ t x, divergence (U t) x = 0)
    (hwd : ∀ t x, divergence (w t) x = 0)
    (heq : ∀ t x, timeDerivative w t x +
      projectedMixedPhysical (U t) (w t) (hU t) (slice_contDiff w hw t)
        (hUp t) (hwp t) x = g t x) (t : ℝ) (p : Plane) :
    deriv (fun s => vorticity w s p) t +
      scalarTransport (U t) (vorticity w t) p +
      scalarTransport (w t) (planarCurl (U t)) p = planarCurl (g t) p := by
  have he : (fun x => timeDerivative w t x +
      projectedMixedPhysical (U t) (w t) (hU t) (slice_contDiff w hw t)
        (hUp t) (hwp t) x) = g t := funext (heq t)
  have hc := congrArg (fun F : Plane → Plane => planarCurl F p) he
  rw [planarCurl_add (timeDerivative_contDiff w hw t)
    (projectedMixedPhysical_contDiff _ _ _ _ _ _),
    planarCurl_projectedMixedPhysical _ _ _ _ _ _ (hUd t) (hwd t)] at hc
  rw [vorticity_deriv w hw]
  unfold vorticity
  simpa only [add_assoc] using hc

/-- An actual Sobolev evolution identity determines the physical equation
pointwise for the smooth representatives. -/
theorem physical_equation_of_hasDerivAt (m : ℕ) (U w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hUp : ∀ t x n, U t (x + shift 1 n) = U t x)
    (hwp : ∀ t x n, w t (x + shift 1 n) = w t x)
    (g : ℝ → Plane → Plane) (hg : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (g t))
    (hgp : ∀ t x n, g t (x + shift 1 n) = g t x) (t : ℝ)
    (heq : HasDerivAt
      (fun s => planarSobolev m (w s) (slice_contDiff w hw s) (hwp s))
      (planarSobolev m (g t) (hg t) (hgp t) -
        projectedMixed m (U t) (w t) (hU t) (slice_contDiff w hw t) (hUp t) (hwp t)) t)
    (x : Plane) :
    timeDerivative w t x +
      projectedMixedPhysical (U t) (w t) (hU t) (slice_contDiff w hw t)
        (hUp t) (hwp t) x = g t x := by
  have hd := SmoothSobolevFamily.hasDerivAt_planarSobolev m w hw hwp t
  have he := eq_sub_iff_add_eq.mp (hd.unique heq)
  let hdt := timeDerivative_contDiff w hw t
  let hdtp := timeDerivative_periodic w hw hwp t
  let hq := projectedMixedPhysical_contDiff (U t) (w t) (hU t)
    (slice_contDiff w hw t) (hUp t) (hwp t)
  let hqp := projectedMixedPhysical_periodic (U t) (w t) (hU t)
    (slice_contDiff w hw t) (hUp t) (hwp t)
  have hs : planarSobolev m
      (fun y => timeDerivative w t y +
        projectedMixedPhysical (U t) (w t) (hU t) (slice_contDiff w hw t)
          (hUp t) (hwp t) y)
      (hdt.add hq) (fun y n => congrArg₂ (· + ·) (hdtp y n) (hqp y n)) =
      planarSobolev m (g t) (hg t) (hgp t) := by
    rw [MixedLinearity.planarSobolev_add m _ _ hdt hq hdtp hqp,
      projectedMixedPhysical_planarSobolev]
    exact he
  exact congrFun (CanonicalLinearizedProjection.physical_eq_of_planarSobolev_eq
    m _ _ (hdt.add hq) (hg t)
      (fun y n => congrArg₂ (· + ·) (hdtp y n) (hqp y n)) (hgp t) hs) x

/-- The genuine H^m equation implies the full physical vorticity equation.
Both the stretching term and the nonlocal Leray projection have been retained. -/
theorem vorticity_equation_of_sobolev (m : ℕ) (U w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hUp : ∀ t x n, U t (x + shift 1 n) = U t x)
    (hwp : ∀ t x n, w t (x + shift 1 n) = w t x)
    (g : ℝ → Plane → Plane) (hg : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (g t))
    (hgp : ∀ t x n, g t (x + shift 1 n) = g t x)
    (hUd : ∀ t x, divergence (U t) x = 0)
    (hwd : ∀ t x, divergence (w t) x = 0)
    (heq : ∀ t, HasDerivAt
      (fun s => planarSobolev m (w s) (slice_contDiff w hw s) (hwp s))
      (planarSobolev m (g t) (hg t) (hgp t) -
        projectedMixed m (U t) (w t) (hU t) (slice_contDiff w hw t) (hUp t) (hwp t)) t)
    (t : ℝ) (p : Plane) :
    deriv (fun s => vorticity w s p) t +
      scalarTransport (U t) (vorticity w t) p +
      scalarTransport (w t) (planarCurl (U t)) p = planarCurl (g t) p :=
  vorticity_equation_of_projected U w hw hU hUp hwp g hUd hwd
    (fun s => physical_equation_of_hasDerivAt m U w hw hU hUp hwp g hg hgp s (heq s)) t p

end FlowAnalysis.LinearizedVorticityEvolution
