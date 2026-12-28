module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceProjection
public import ControlFoundations.WeakControl

/-!
# Invariance under prescribed pressure gradients

An invisible force is orthogonal to every real solenoidal field at almost
every time. This holds for spatial gradients with no time smoothness
requirement. The same two smooth scalar coefficients and the same
velocity then solve the forced problem, with all endpoint properties
unchanged. This argument applies to every observation subspace for which
a zero-force control is available.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.InvisibleForce

open Set MeasureTheory FlowAnalysis Registry ForceProjection
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

def Invisible (T : ℝ) (f : ℝ → L2) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v, Velocity v → pairing (f t) v = 0

variable {r : ℕ} {T ν : ℝ} {f u : ℝ → L2} {u₀ target : L2}

theorem invisible_iff (hf : PrescribedForce r T f) :
    Invisible T f ↔ ∀ᵐ t ∂volume.restrict (Icc 0 T), project (f t) = 0 := by
  constructor
  · intro hi
    filter_upwards [hi,hf.2] with t ht hr
    exact (kernel_iff hr).mpr ht
  · intro hp
    filter_upwards [hp,hf.2] with t ht hr
    exact (kernel_iff hr).mp ht

theorem mean_zero (hf : PrescribedForce r T f) (hi : Invisible T f) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), mean (f t) = 0 := by
  filter_upwards [(invisible_iff hf).mp hi] with t ht
  rw [← project_mean,ht]
  funext i
  change (∫ q, (0 : Lp ℂ 2 haar) q ∂haar) = 0
  simp

theorem integral_mean_zero (hT : 0 ≤ T) (hf : PrescribedForce r T f) (hi : Invisible T f) :
    (∫ t in (0 : ℝ)..T, mean (f t)) = 0 := by
  have he : (fun t => mean (f t)) =ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) :=
    mean_zero hf hi
  rw [ForceProjection.integral_congr he (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩),
    intervalIntegral.integral_zero]

theorem solution (hf : PrescribedForce r T f) (hi : Invisible T f)
    {g : Fin 2 → C(Torus,Plane)} {c : Fin 2 → ℝ → ℝ}
    (hu : Solution ν T u₀ (totalForce 0 g c) u) :
    Solution ν T u₀ (totalForce f g c) u := by
  refine control_congr ?_ hu
  filter_upwards [(invisible_iff hf).mp hi] with t ht
  rw [Pi.zero_apply,map_zero,ht]

/-- The pressure can vary in time. The quantifier over the scalar
potential comes after the almost-everywhere quantifier in time. -/
def IsGradient (h : L2) : Prop :=
  ∃ p : C(Torus, ℝ), ContDiff ℝ (⊤ : ℕ∞) (scalarLift p) ∧
    ∀ i, ∀ᵐ q ∂haar,
      h i q = (fderiv ℝ (scalarLift p) (representative q) (direction i) : ℂ)

theorem gradient_pairing {h v : L2} (hh : IsGradient h) (hv : IsWeaklySolenoidal v) :
    pairing h v = 0 := by
  obtain ⟨p,hp,he⟩ := hh
  let φ : C(Torus, ℂ) := ⟨fun q => p q, Complex.continuous_ofReal.comp p.continuous⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => φ (toTorus x)) :=
    Complex.ofRealCLM.contDiff.comp hp
  have hd (x d : Plane) : fderiv ℝ (fun y : Plane => φ (toTorus y)) x d =
      (fderiv ℝ (scalarLift p) x d : ℂ) := by
    have hd' := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hp.differentiable (by simp)) x).hasFDerivAt
    exact congrArg (fun A : Plane →L[ℝ] ℂ => A d) hd'.fderiv
  have hinner : inner ℂ h v = 0 := by
    rw [PiLp.inner_apply]
    refine Eq.trans ?_ (hv φ hφ)
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he i] with q hq
    simp only [RCLike.inner_apply, hq, hd, mul_comm]
  rw [pairing,hinner,Complex.zero_re]

theorem invisible_of_gradient (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsGradient (f t)) :
    Invisible T f := by
  filter_upwards [h] with t ht
  exact fun _ hv => gradient_pairing ht hv.2

/-- A continuous vector representative of a classical pressure gradient
satisfies the distributional orthogonality condition. -/
theorem isGradient_of_lift (H : C(Torus,Plane)) (p : C(Torus,ℝ))
    (hp : ContDiff ℝ (⊤ : ℕ∞) (scalarLift p)) (hH : lift H = gradient (scalarLift p)) :
    IsGradient (toL2 H) := by
  refine ⟨p,hp,?_⟩
  intro i
  filter_upwards [Momentum.toL2_component_ae H i] with q hq
  have he : toTorus (representative q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  have hval : H q = gradient (scalarLift p) (representative q) := by
    simpa only [lift,he] using congrFun hH (representative q)
  rw [hq,hval]
  fin_cases i <;> rfl

/-- In particular the pressure may be multiplied by any scalar L² time
function. We check the full prescribed-force integrability assumption. -/
theorem scaled_gradient (r : ℕ) (H : C(Torus,Plane)) (hH : IsSmooth H)
    (hgrad : IsGradient (toL2 H)) (a : ℝ → ℝ)
    (ha : MemLp a 2 (volume.restrict (Icc 0 T))) :
    PrescribedForce r T (fun t => a t • toL2 H) ∧
      Invisible T (fun t => a t • toL2 H) := by
  let m := max 2 r - 1
  let w := PeriodRealSobolev.realize period_pos (m : ℝ) (WeakTest.spatial H hH)
  have hw (t : ℝ) : (a t • w).val = a t • toL2 H := by
    rw [WeakTest.toL2_spatial H hH, ← PeriodRealSobolev.realize_underlying _ (m : ℝ)]
    rfl
  have hreal : IsReal (toL2 H) := by
    intro i
    filter_upwards [Momentum.toL2_component_ae H i] with q hq
    rw [hq,Complex.conj_ofReal]
  refine ⟨⟨⟨ha.aestronglyMeasurable.smul aestronglyMeasurable_const,?_,?_⟩,?_⟩,?_⟩
  · exact Filter.Eventually.of_forall fun t => by
      change MemHs m (a t • toL2 H)
      rw [← hw t]
      exact SobolevNorm.memHs m _
  · apply (ha.integrable_sq.mul_const ((period * ‖w‖) ^ 2)).congr
    filter_upwards [] with t
    rw [← hw, ForceBochner.norm_eq, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  · filter_upwards [] with t
    intro i
    have hs : (fun q => (a t • toL2 H) i q) =ᵐ[haar] (fun q => a t • toL2 H i q) :=
      Lp.coeFn_smul (a t) (toL2 H i)
    filter_upwards [hs,hreal i] with q hq hr
    rw [hq,Complex.real_smul,map_mul,Complex.conj_ofReal,hr]
  · filter_upwards [] with t
    intro v hv
    rw [Momentum.pairing_smul_left, gradient_pairing hgrad hv.2, mul_zero]

end ControlFoundations.InvisibleForce
