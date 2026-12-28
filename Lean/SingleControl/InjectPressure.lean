module
public import SingleControl.InjectCompact
public import Boundary.WallBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dissipation and maximum principle imply the two injection estimates -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 370000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

variable {r : ℝ} {f : ℝ → Plane → ℝ}

private theorem velocity_norm (dom : Domain Ω Γ) {q ψ : Scalar Ω} {D : H Ω}
    (hp : WeakPoisson q ψ D) : ‖val Ω (reconstruction dom.curl_bijective q)‖ = ‖D‖ := by
  obtain ⟨V,hv⟩ := h2_of_smooth dom.isOpen dom.bounded dom.smooth _ _ _ hp
  have ht : turnField Ω (V.val 0) ∈ Solenoidal Ω := by
    rw [hv]
    exact hp.graph.zeroTrace.tangent
  let u : X Ω := ⟨turnJet V.val,turnJet_mem V.property,ht⟩
  have hΔ := laplacian_ae dom.isOpen V q (by rw [hv]; exact hp.test)
  have hc : curl Ω u = q := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω u.val,turnField_ae (V.val 1),turnField_ae (V.val 2),hΔ]
      with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (V.val 1) x 1 - turnField Ω (V.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  rw [← hc,reconstruction_curl,← hv]
  exact turnField_norm _

/-- The boundary layer has small kinetic energy despite its large vorticity.
This follows directly from the weak equation and its integrated dissipation. -/
theorem kinetic (dom : Domain Ω Γ) (hp : WallPath 1 S 0 P G f) (h₀ : P 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ‖val Ω (velocity dom P t)‖^2 ≤ t * work S G := by
  obtain ⟨D,_,hd⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨ψ,hψ⟩ := hd (P t)
  have hψ' : WeakPoisson (P t-P 0) ψ (D (P t)) := by rw [h₀,sub_zero]; exact hψ
  have h := Reset.flux_increment hp.equation hp.flux ht hψ'
  rw [velocity,velocity_norm dom hψ]
  simpa only [work,Pi.zero_apply,zero_apply,one_smul,zero_sub,norm_neg] using h

theorem bounded_profile (dom : Domain Ω Γ) (hr : 0 < r) (hm : 0 ≤ M)
    (hp : WallPath 1 (r^2) 0 P G f) (h₀ : P 0 = 0)
    (hz : ∀ t ∈ Icc 0 (r^2), ‖P t‖^2 ≤ M/r) (hg : work (r^2) G ≤ M/r) :
    Bounded dom (r^2) M P := by
  refine ⟨hp.continuous.aestronglyMeasurable measurableSet_Icc,
    ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => ?_)⟩
  apply le_of_sq_le_sq _ hm
  rw [mul_pow]
  have ht' := (kinetic dom hp h₀ ht).trans
    (mul_le_mul ht.2 hg (work_nonneg _ _) (sq_nonneg _))
  exact (mul_le_mul ht' (hz t ht) (sq_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem scalar_four (hk : 0 ≤ K) (x : Scalar Ω) (h : MemLp ⇑x 4 μ) (hh : ∀ᵐ y ∂μ, |x y| ≤ K) :
    scalarFour x ^ 2 ≤ K * ‖x‖ := by
  have hi := h.integrable_norm_pow (p := 4) (by norm_num)
  have hj := ((Lp.memLp x).integrable_norm_pow (p := 2) (by norm_num)).const_mul (K^2)
  have he := integral_mono_ae hi hj (by
    filter_upwards [hh] with y hy
    change ‖x y‖^4 ≤ K^2 * ‖x y‖^2
    rw [Real.norm_eq_abs,show |x y|^4 = |x y|^2 * |x y|^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2) (sq_nonneg _))
  rw [integral_const_mul,← Lp.norm_sq_eq_integral_norm_sq,
    FlowAnalysis.CompactLadyzhenskaya.integral_norm_pow_eq _
      (Lp.aestronglyMeasurable x) 4 (by norm_num)] at he
  apply le_of_sq_le_sq _ (mul_nonneg hk (norm_nonneg _))
  rw [← pow_mul,mul_pow]
  simpa [scalarFour] using he


theorem mixed_profile (dom : Domain Ω Γ) (hr : 0 < r) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hp : WallPath 1 (r^2) 0 P G f) (h₀ : P 0 = 0)
    (hz : ∀ t ∈ Icc 0 (r^2), ‖P t‖^2 ≤ M/r)
    (hf : ∀ t ∈ Icc 0 (r^2), ∀ x ∈ frontier Ω, |f t x| ≤ K/r) :
    Mixed (r^2) (K*Real.sqrt M*Real.sqrt r) P := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have h : AEStronglyMeasurable P (volume.restrict (Icc 0 (r^2))) :=
    hp.continuous.aestronglyMeasurable measurableSet_Icc
  have hi : ∀ᵐ x ∂μ, |P 0 x| ≤ K/r := by
    rw [h₀]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx,Pi.zero_apply,abs_zero]
    positivity
  let N := (K/r)*Real.sqrt (M/r)
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 (r^2)) :
      MemLp ⇑(P t) 4 μ ∧ scalarFour (P t)^2 ≤ N := by
    have hx := hp.bound_abs dom zero_le_one hi
      (ae_restrict_of_forall_mem measurableSet_Icc hf) ht
    have hl : MemLp ⇑(P t) 4 μ := MemLp.of_bound (Lp.aestronglyMeasurable _) (K/r)
      (hx.mono (fun _ hh => by rwa [Real.norm_eq_abs]))
    exact ⟨hl,(scalar_four (by positivity) _ hl hx).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hz t ht)) (by positivity))⟩
  have h₂ : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (r^2)),
      MemLp ⇑(P t) 4 μ ∧ scalarFour (P t)^2 ≤ N := ae_restrict_of_forall_mem measurableSet_Icc h₁
  have h₃ : Integrable (fun t => scalarFour (P t)^2) (volume.restrict (Icc 0 (r^2))) :=
    (integrable_const N).mono' ((scalarFour_aestronglyMeasurable h).pow 2)
      (h₂.mono (fun t ht => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact ht.2))
  refine ⟨h,h₂.mono (fun _ ht => ht.1),h₃,?_⟩
  have h₄ := integral_mono_ae h₃ (integrable_const N) (h₂.mono (fun _ ht => ht.2))
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (sq_nonneg _),smul_eq_mul] at h₄
  refine h₄.trans_eq ?_
  unfold N
  rw [Real.sqrt_div hm]
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

end SingleControl.Injection
