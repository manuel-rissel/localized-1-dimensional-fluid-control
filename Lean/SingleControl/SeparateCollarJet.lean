module
public import SingleControl.SeparateCollarChart
public import SingleControl.Collar
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import FlowAnalysis.PlanarHarmonic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Harmonic fields in a translated arclength chart

The columns of the coordinate map are (1 - κ d) τ and -n, in positive
orientation. We use the Euclidean trace of the physical Hessian throughout.
-/

@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open FlowAnalysis.PlanarHarmonic SingleControl.Rigidity
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {f g : Plane → ℝ}
  {A : Arc} {κ : ℝ → ℝ} {J : Set ℝ} {s d : ℝ}

/-- The determinant of the two physical gradients, in Cartesian coordinates. -/
def physicalPoisson (f g : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (1,0) * fderiv ℝ g x (0,1) - fderiv ℝ f x (0,1) * fderiv ℝ g x (1,0)

theorem poisson_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (physicalPoisson f g) := by
  have h₁ (v : Plane) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₂ (v : Plane) : ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((h₁ (1,0)).mul (h₂ (0,1))).sub ((h₁ (0,1)).mul (h₂ (1,0)))

def pullCollar (A : Arc) (f : Plane → ℝ) : Collar :=
  ⟨fun s d => f (inwardChart A s d)⟩

theorem pullCollar_trace (A : Arc) (f : Plane → ℝ) :
    (pullCollar A f).trace = f ∘ A.point := by
  funext s
  simp only [Collar.trace,pullCollar,inwardChart_zero,Function.comp_apply]

theorem pullCollar_inward (A : Arc) (hf : ContDiff ℝ ∞ f) (s r : ℝ) :
    (pullCollar A f).inward s r = fderiv ℝ f (inwardChart A s r) (-A.normal s) :=
  ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (inwardChart_d A s r)).deriv

theorem pullCollar_wall (A : Arc) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    (pullCollar A f).wall s = fderiv ℝ f (A.point s) (-A.normal s) := by
  rw [Collar.wall,pullCollar_inward A hf,inwardChart_zero]

theorem pullCollar_tangent (h : Frenet A κ J) (hs : s ∈ J) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    (pullCollar A f).tangent s r =
      fderiv ℝ f (inwardChart A s r) ((1 - κ s * r) • arcT A s) :=
  ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f := fun t => inwardChart A t r) s (inwardChart_s h hs r)).deriv

/-- The Hessian and variation of the direction both enter a moving
directional derivative. -/
private theorem moving_derivative (hf : ContDiff ℝ ∞ f) {x v : ℝ → Plane} {a b : Plane}
    (hx : HasDerivAt x a s) (hv : HasDerivAt v b s) :
    HasDerivAt (fun t => fderiv ℝ f (x t) (v t))
      (fderiv ℝ (fderiv ℝ f) (x s) a (v s) + fderiv ℝ f (x s) b) s :=
  (((hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt s hx).clm_apply hv

/-- Interchange of the two actual partial derivatives, including on the
outer side where no equation is assumed. -/
theorem pullCollar_mixed_at (h : Frenet A κ J) (hs : s ∈ J) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt ((pullCollar A f).tangent s)
      (deriv (fun t => (pullCollar A f).inward t r) s) r := by
  have hd : HasDerivAt (fun w => (1 - κ s * w) • arcT A s) (-(κ s • arcT A s)) r := by
    refine ((((hasDerivAt_id' r).const_mul (κ s)).const_sub 1).smul_const
      (arcT A s)).congr_deriv ?_
    simp
  have hsym : IsSymmSndFDerivAt ℝ f (inwardChart A s r) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hw := moving_derivative hf (x := fun t => inwardChart A t r) (inwardChart_s h hs r)
    (normal_derivative h hs).neg
  simp only [Pi.neg_apply] at hw
  rw [show (fun t => (pullCollar A f).inward t r) = _ from
      funext fun t => pullCollar_inward A hf t r,hw.deriv,
    show (pullCollar A f).tangent s = _ from funext (pullCollar_tangent h hs hf)]
  refine (moving_derivative hf (inwardChart_d A s r) hd).congr_deriv ?_
  rw [hsym]

theorem pullCollar_mixed (h : Frenet A κ J) (hs : s ∈ J) (hf : ContDiff ℝ ∞ f) :
    HasDerivAt ((pullCollar A f).tangent s) (deriv (pullCollar A f).wall s) 0 :=
  pullCollar_mixed_at h hs hf 0

theorem pullCollar_dd_at (A : Arc) (hf : ContDiff ℝ ∞ f) (s r : ℝ) :
    HasDerivAt ((pullCollar A f).inward s)
      (fderiv ℝ (fderiv ℝ f) (inwardChart A s r) (-A.normal s) (-A.normal s)) r := by
  rw [show (pullCollar A f).inward s = _ from funext (pullCollar_inward A hf s)]
  refine (moving_derivative hf (inwardChart_d A s r)
    (hasDerivAt_const r (-A.normal s))).congr_deriv ?_
  rw [map_zero,add_zero]

theorem pullCollar_dd (A : Arc) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    HasDerivAt ((pullCollar A f).inward s)
      (fderiv ℝ (fderiv ℝ f) (A.point s) (-A.normal s) (-A.normal s)) 0 := by
  simpa only [inwardChart_zero] using pullCollar_dd_at A hf s 0

/-- Only the derivative of the metric factor is needed. On the wall
this factor is constant as a function of arclength. -/
theorem pullCollar_ss_at (h : Frenet A κ J) (ho : IsOpen J) (hs : s ∈ J)
    (hf : ContDiff ℝ ∞ f) {r a : ℝ} (ha : HasDerivAt (fun t => 1 - κ t * r) a s) :
    deriv (fun t => (pullCollar A f).tangent t r) s =
      (1 - κ s * r)^2 * fderiv ℝ (fderiv ℝ f) (inwardChart A s r) (arcT A s) (arcT A s) +
      a * fderiv ℝ f (inwardChart A s r) (arcT A s) +
      (1 - κ s * r) * κ s * (pullCollar A f).inward s r := by
  have he : (fun t => (pullCollar A f).tangent t r) =ᶠ[𝓝 s]
      fun t => fderiv ℝ f (inwardChart A t r) ((1 - κ t * r) • arcT A t) :=
    (ho.eventually_mem hs).mono fun _ ht => pullCollar_tangent h ht hf r
  have h₂ := moving_derivative hf (x := fun t => inwardChart A t r) (inwardChart_s h hs r)
    (v := fun t => (1 - κ t * r) • arcT A t) (ha.smul (tangent_derivative h hs))
  rw [he.deriv_eq,h₂.deriv,pullCollar_inward A hf]
  simp only [map_add,map_smul,smul_apply,smul_eq_mul]
  ring

theorem pullCollar_ss (h : Frenet A κ J) (ho : IsOpen J) (hs : s ∈ J) (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (pullCollar A f).trace) s =
      fderiv ℝ (fderiv ℝ f) (A.point s) (arcT A s) (arcT A s) + κ s * (pullCollar A f).wall s := by
  have ha : HasDerivAt (fun t => 1 - κ t * 0) 0 s := by
    simpa only [mul_zero,sub_zero] using hasDerivAt_const s (1:ℝ)
  simpa only [inwardChart_zero,mul_zero,sub_zero,zero_mul,one_pow,one_mul,add_zero] using!
    pullCollar_ss_at h ho hs hf ha

private theorem diagonal_form (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (v : Plane) :
    B v v = v.1^2 * B (1,0) (1,0) + v.2^2 * B (0,1) (0,1) +
      v.1 * v.2 * (B (1,0) (0,1) + B (0,1) (1,0)) := by
  have he : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by simp
  calc
    B v v = B (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane))
        (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) :=
      congrArg₂ (fun p q => B p q) he he
    _ = _ := by
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
      ring

theorem hessian_trace (h : Frenet A κ J) (hs : s ∈ J) (f : Plane → ℝ) (x : Plane) :
    fderiv ℝ (fderiv ℝ f) x (arcT A s) (arcT A s) +
      fderiv ℝ (fderiv ℝ f) x (-A.normal s) (-A.normal s) = coordinateLaplacian f x := by
  rw [coordinateLaplacian,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  change _ = fderiv ℝ (fderiv ℝ f) x (1,0) (1,0) + fderiv ℝ (fderiv ℝ f) x (0,1) (0,1)
  rw [diagonal_form _ (arcT A s),diagonal_form _ (-A.normal s)]
  simp only [arcT,Arc.normal,Prod.fst_neg,Prod.snd_neg]
  linear_combination (fderiv ℝ (fderiv ℝ f) x (1,0) (1,0) +
    fderiv ℝ (fderiv ℝ f) x (0,1) (0,1)) * h.unit s hs

/-- The full signed-distance Laplace identity. Multiplication by the cube
of the metric factor avoids a separate chart nonsingularity hypothesis. -/
theorem pullCollar_metric (h : Frenet A κ J) (ho : IsOpen J) (hs : s ∈ J)
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (hk : DifferentiableAt ℝ κ s) :
    (1 - κ s * r)^3 * deriv ((pullCollar A f).inward s) r -
      (1 - κ s * r)^2 * κ s * (pullCollar A f).inward s r +
      (1 - κ s * r) * deriv (fun t => (pullCollar A f).tangent t r) s +
      deriv κ s * r * (pullCollar A f).tangent s r =
      (1 - κ s * r)^3 * coordinateLaplacian f (inwardChart A s r) := by
  have ha : HasDerivAt (fun t => 1 - κ t * r) (-(deriv κ s * r)) s :=
    (hk.hasDerivAt.mul_const r).const_sub 1
  rw [(pullCollar_dd_at A hf s r).deriv,pullCollar_ss_at h ho hs hf ha,
    pullCollar_tangent h hs hf,← hessian_trace h hs f,map_smul,smul_eq_mul]
  ring

/-- The Laplace equation on the wall in signed distance coordinates. -/
theorem pullCollar_laplacian (h : Frenet A κ J) (ho : IsOpen J) (hs : s ∈ J)
    (hf : ContDiff ℝ ∞ f) :
    deriv ((pullCollar A f).inward s) 0 - κ s * (pullCollar A f).wall s +
      deriv (deriv (pullCollar A f).trace) s = coordinateLaplacian f (A.point s) := by
  rw [(pullCollar_dd A hf s).deriv,pullCollar_ss h ho hs hf,← hessian_trace h hs f]
  ring

theorem pullCollar_solution (h : Frenet A κ J) (ho : IsOpen J) (hs : s ∈ J)
    (hf : ContDiff ℝ ∞ f) (hh : coordinateLaplacian f (A.point s) = 0) :
    Collar.Solution (pullCollar A f) (κ s) s := by
  refine ⟨pullCollar_mixed h hs hf,(pullCollar_dd A hf s).differentiableAt,?_⟩
  linear_combination pullCollar_laplacian h ho hs hf + hh

private theorem coordinate_linear (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v.1 * L (1,0) + v.2 * L (0,1) := by
  have he : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by simp
  exact (congrArg L he).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

theorem pullCollar_bracket (h : Frenet A κ J) (hs : s ∈ J) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 1 - κ s * r ≠ 0) :
    Collar.bracket (pullCollar A f) (pullCollar A g) (κ s) s r =
      physicalPoisson f g (inwardChart A s r) := by
  rw [Collar.bracket,pullCollar_tangent h hs hf,pullCollar_tangent h hs hg,
    pullCollar_inward A hf,pullCollar_inward A hg,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    div_eq_iff hr]
  let x := inwardChart A s r
  rw [coordinate_linear (fderiv ℝ f x) (arcT A s),coordinate_linear (fderiv ℝ g x) (arcT A s),
    coordinate_linear (fderiv ℝ f x) (-A.normal s),coordinate_linear (fderiv ℝ g x) (-A.normal s)]
  simp only [arcT,Arc.normal,Prod.fst_neg,Prod.snd_neg,physicalPoisson]
  linear_combination ((1 - κ s * r) * (fderiv ℝ f x (1,0) * fderiv ℝ g x (0,1) -
    fderiv ℝ f x (0,1) * fderiv ℝ g x (1,0))) * h.unit s hs

/-- The equality holds on an open normal segment, so it can be differentiated
at the boundary even when the harmonicity hypothesis is one-sided. -/
theorem pullCollar_bracket_deriv (h : Frenet A κ J) (hs : s ∈ J) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    deriv (Collar.bracket (pullCollar A f) (pullCollar A g) (κ s) s) 0 =
      fderiv ℝ (physicalPoisson f g) (A.point s) (-A.normal s) := by
  have hc : ContinuousAt (fun r => 1 - κ s * r) (0:ℝ) := by fun_prop
  have he : Collar.bracket (pullCollar A f) (pullCollar A g) (κ s) s =ᶠ[𝓝 0]
      (pullCollar A (physicalPoisson f g)).u s :=
    (hc.eventually_ne (y := 0) (by simp)).mono fun _ hr => pullCollar_bracket h hs hf hg hr
  exact he.deriv_eq.trans (pullCollar_wall A (poisson_smooth hf hg) s)

/-- Continuity of the physical Hessian extends the interior equation to
the wall. No equation is imposed on the exterior extension. -/
theorem collar_laplacian_on_inlet (dom : Domain Ω Γ) (hs : s ∈ Ioo 0 c.L)
    (hf : ContDiff ℝ ∞ f) (hh : ∀ x ∈ Ω, coordinateLaplacian f x = 0) :
    coordinateLaplacian f (c.ξ s) = 0 := by
  have hc : Continuous (coordinateLaplacian f) := by
    have h₂ := ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    unfold coordinateLaplacian
    simp only [iteratedFDeriv_two_apply]
    exact ((h₂.clm_apply continuous_const).clm_apply continuous_const).add
      ((h₂.clm_apply continuous_const).clm_apply continuous_const)
  obtain ⟨U,_,hU⟩ := dom.arc
  have hx : c.ξ s ∈ frontier Ω := (hU.subset (c.wall (Or.inl (Ioo_subset_Icc_self hs)))).2
  exact closure_minimal (t := {x | coordinateLaplacian f x = 0}) (fun x hx => hh x hx)
    (isClosed_eq hc continuous_const) (frontier_subset_closure hx)

/-- The inward derivative of the Cartesian bracket, expressed in the two
wall jets. The interior equation suffices for both functions. -/
theorem collar_jet_identity (dom : Domain Ω Γ) (hs : s ∈ Ioo 0 c.L)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : ∀ x ∈ Ω, coordinateLaplacian f x = 0) (hv : ∀ x ∈ Ω, coordinateLaplacian g x = 0) :
    wallD c (physicalPoisson f g) s = Jet.normal (curvature (inlet c) s)
      ((pullCollar (inlet c) f).jet s) ((pullCollar (inlet c) g).jet s) := by
  have h := frenet_inlet c
  exact (pullCollar_bracket_deriv h hs hf hg).symm.trans (Collar.derivative
    (pullCollar_solution h isOpen_Ioo hs hf (collar_laplacian_on_inlet dom hs hf hu))
    (pullCollar_solution h isOpen_Ioo hs hg (collar_laplacian_on_inlet dom hs hg hv)))

theorem pullCollar_copy (hf : ContDiff ℝ ∞ f)
    (cf : ∀ᶠ t in 𝓝 s, f (c.ξ (t+d)) = f (c.ξ t) ∧ wallD c f (t+d) = wallD c f t) :
    Collar.Copy (pullCollar (inlet c) f) (pullCollar ((inlet c).shift d) f) s := by
  refine ⟨?_,?_⟩
  · rw [pullCollar_trace,pullCollar_trace]
    exact cf.mono fun _ ht => ht.1.symm
  · filter_upwards [cf] with t ht
    rw [pullCollar_wall _ hf,pullCollar_wall _ hf]
    exact ht.2.symm

/-- A physical criterion for the full response data at two translated
points. The inputs are ordinary wall measurements of the two streams
and their Cartesian Poisson bracket. -/
theorem collar_responses (hs : s ∈ Ioo 0 c.L) (ht : s+d ∈ Ioo 0 c.L)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf₁ : coordinateLaplacian f (c.ξ s) = 0) (hg₁ : coordinateLaplacian g (c.ξ s) = 0)
    (hf₂ : coordinateLaplacian f (c.ξ (s+d)) = 0) (hg₂ : coordinateLaplacian g (c.ξ (s+d)) = 0)
    (cf : ∀ᶠ t in 𝓝 s, f (c.ξ (t+d)) = f (c.ξ t) ∧ wallD c f (t+d) = wallD c f t)
    (cg : ∀ᶠ t in 𝓝 s, g (c.ξ (t+d)) = g (c.ξ t) ∧ wallD c g (t+d) = wallD c g t)
    (ha : deriv (f ∘ c.ξ) s = 1) (hb : (g ∘ c.ξ) =ᶠ[𝓝 s] 0)
    (hd : wallD c g s ≠ 0)
    (he : wallD c (physicalPoisson f g) (s+d) = wallD c (physicalPoisson f g) s) :
    Collar.Responses (curvature (inlet c) s) (curvature (inlet c) (s+d)) s := by
  let K := (fun t => t+d) ⁻¹' Ioo 0 c.L
  have hK : IsOpen K := isOpen_Ioo.preimage (continuous_id'.add continuous_const)
  have hs' : s ∈ K := ht
  have h := frenet_inlet c
  have h' := h.shift (d := d) (K := K) (fun _ hu => hu)
  refine ⟨pullCollar (inlet c) f,pullCollar (inlet c) g,
    pullCollar ((inlet c).shift d) f,pullCollar ((inlet c).shift d) g,
    pullCollar_solution h isOpen_Ioo hs hf hf₁,pullCollar_solution h isOpen_Ioo hs hg hg₁,
    pullCollar_solution h' hK hs' hf hf₂,pullCollar_solution h' hK hs' hg hg₂,
    pullCollar_copy hf cf,pullCollar_copy hg cg,?_,?_,?_,?_⟩
  · rw [pullCollar_trace]
    exact ha
  · rw [pullCollar_trace]
    exact hb
  · rw [pullCollar_wall _ hg]
    exact hd
  · exact (pullCollar_bracket_deriv h hs hf hg).trans
      (he.symm.trans (pullCollar_bracket_deriv h' hs' hf hg).symm)

end SingleControl.Separate
