module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Transit
public import FlowAnalysis.PeriodicFlowJacobian
public import FlowAnalysis.LocalizedPeriodicLift
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Extending the steady field

On a bounded set a smooth stream function can be cut off and periodized
after dilation. This lets us use the periodic proof of global existence,
joint smoothness and area preservation. The extension agrees with the
original velocity on the closure of the fluid domain.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
namespace Extension
open Set Filter FlowAnalysis
open scoped Topology

abbrev Plane := ℝ × ℝ

def field (ψ : Plane → ℝ) (p : Plane) : Plane :=
  (-(fderiv ℝ ψ p (0,1)), fderiv ℝ ψ p (1,0))

theorem field_smooth {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (field ψ) := by
  have hd := h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (hd.clm_apply contDiff_const).neg.prodMk (hd.clm_apply contDiff_const)

theorem field_div {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    PhysicalStress.divergence (field ψ) x = 0 := by
  have hs := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hd := (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  change fderiv ℝ (-(fun y => fderiv ℝ ψ y (0,1))) x (1,0) +
    fderiv ℝ (fun y => fderiv ℝ ψ y (1,0)) x (0,1) = 0
  rw [fderiv_neg, fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp [hs (1, 0) (0, 1)]

/-- The unit-period stream is ψ(R·)/R² near the scaled set. -/
theorem periodize_stream {K : Set Plane} (hk : Bornology.IsBounded K)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ (R : ℝ) (A : PeriodicForwardFlow.Field), 0 < R ∧
      (∀ p, PhysicalStress.divergence A.value p = 0) ∧
      ∀ x ∈ K, R • A.value (R⁻¹ • x) = field ψ x := by
  obtain ⟨r,hr,hb⟩ := hk.exists_pos_norm_le
  let R := 8*r
  have hR : 0 < R := by unfold R; positivity
  let χ := LocalizedPeriodicLift.cutoff (r := 1/4) (R := 1/2) (by norm_num) (by norm_num)
  let g : Plane → ℝ := fun q => (R^2)⁻¹ • ψ (R • q)
  let u : Plane → ℝ := fun q => χ q * g q
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    χ.contDiff.mul ((contDiff_const (c := (R^2)⁻¹)).smul (hψ.comp ((contDiff_const (c := R)).smul contDiff_id)))
  have hc : HasCompactSupport u := χ.hasCompactSupport.mul_right
  have hs (q : Plane) (hq : u q ≠ 0) : ‖q‖ ≤ (1/4+1/2)/2 :=
    LocalizedPeriodicLift.cutoff_support_norm (by norm_num) (by norm_num) q
      (fun e => hq (by change χ q * g q = 0; rw [show χ q = 0 from e, zero_mul]))
  let p := Periodization.periodize 1 u
  have hp := Periodization.contDiff_periodize zero_lt_one hc hu
  have periodic : ∀ q n, field p (q + Periodization.shift 1 n) = field p q := by
    intro q n
    simp only [field, PeriodicForwardFlow.fderiv_periodic p (Periodization.periodize_shift 1 u)]
  refine ⟨R, ⟨field p,field_smooth hp,periodic⟩, hR, field_div hp, ?_⟩
  intro x hx
  have small : ‖R⁻¹ • x‖ < 1/4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR]
    unfold R
    linarith [hb x hx]
  have he : p =ᶠ[𝓝 (R⁻¹ • x)] g := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds small)] with q hq
    have hχ : χ q = 1 := χ.one_of_mem_closedBall (by simpa [χ, LocalizedPeriodicLift.cutoff]
      using hq.le)
    rw [show p q = u q from Periodization.periodize_eq_of_support_margin
      zero_lt_one hs q (by linarith), show u q = χ q * g q from rfl, hχ, one_mul]
  have deriv (v : Plane) : fderiv ℝ p (R⁻¹ • x) v = R⁻¹ * fderiv ℝ ψ x v := by
    have e := ((hψ.differentiable (by simp) (R • (R⁻¹ • x))).hasFDerivAt.comp
      (R⁻¹ • x) ((hasFDerivAt_id (𝕜 := ℝ) (R⁻¹ • x)).const_smul R)).const_smul ((R^2)⁻¹)
    rw [he.fderiv_eq (𝕜 := ℝ)]
    change fderiv ℝ ((R^2)⁻¹ • (ψ ∘ (fun p : Plane => R • p))) (R⁻¹ • x) v = _
    rw [e.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_inv_smul₀ hR.ne', map_smul,
      smul_eq_mul]
    field_simp
  change R • field p (R⁻¹ • x) = field ψ x
  ext <;> simp [field,deriv,hR.ne']

/-- The complete flow on the plane obtained by undoing the dilation. -/
structure Flow (K : Set Plane) (ψ : Plane → ℝ) where
  Z : Plane → Plane
  Φ : ℝ → Plane → Plane
  agree : ∀ x ∈ K, Z x = field ψ x
  smooth : ContDiff ℝ (⊤ : ℕ∞) Z
  identity : ∀ x, Φ 0 x = x
  group : ∀ s t x, Φ (s+t) x = Φ s (Φ t x)
  curve : ∀ x t, HasDerivAt (fun r => Φ r x) (Z (Φ t x)) t
  joint : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => Φ q.1 q.2)
  area : ∀ t x, LinearMap.det (fderiv ℝ (Φ t) x).toLinearMap = 1
  bounded : ∃ A : ℝ, ∀ z, ‖Z z‖ ≤ A

open PeriodicForwardFlow in
theorem exists_extension {K : Set Plane} (hk : Bornology.IsBounded K)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Nonempty (Flow K ψ) := by
  obtain ⟨R,A,hR,hd,hA⟩ := periodize_stream hk ψ hψ
  let Z := fun x : Plane => R • A.value (R⁻¹ • x)
  let Φ := fun (t : ℝ) (x : Plane) => R • flow A t (R⁻¹ • x)
  refine ⟨⟨Z,Φ,hA,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (contDiff_const (c := R)).smul (A.smooth.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id))
  · intro x
    simp only [Φ, flow_zero, smul_inv_smul₀ hR.ne']
  · intro s t x
    simp only [Φ, flow_add, inv_smul_smul₀ hR.ne']
  · intro x t
    unfold Z Φ
    rw [inv_smul_smul₀ hR.ne']
    exact (flow_hasDerivAt A t (R⁻¹ • x)).const_smul R
  · exact (contDiff_const (c := R)).smul ((PeriodicFlowJoint.flow_contDiff A).comp
      (contDiff_fst.prodMk ((contDiff_const (c := R⁻¹)).smul contDiff_snd)))
  · intro t x
    have hx := (PeriodicFlowDerivative.flow_hasFDerivAt_space A t
      (R⁻¹ • x)).differentiableAt.hasFDerivAt
    have hz := (hx.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)).const_smul R
    have hΦ : fderiv ℝ (Φ t) x = fderiv ℝ (flow A t) (R⁻¹ • x) := by
      change fderiv ℝ (R • (flow A t ∘ (fun p : Plane => R⁻¹ • p))) x = _
      rw [hz.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_inv_smul₀ hR.ne']
    rw [hΦ]
    exact PeriodicFlowJacobian.fderiv_flow_det_eq_one A hd t (R⁻¹ • x)

  · refine ⟨R * speedBound A, fun z => ?_⟩
    rw [show Z z = R • A.value (R⁻¹ • z) from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (norm_le_speedBound A _) hR.le

end Extension
end LocalizedBoundary
