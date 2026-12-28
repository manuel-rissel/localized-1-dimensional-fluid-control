module
public import SingleControl.ResetEvolutionTerminal

/-! # The spatial averaging kernel and the ideal reset -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


local notation "μ" => volume.restrict Ω

theorem one_mem (dom : Domain Ω Γ) : MemLp (fun _ : Plane => (1:ℝ)) 2 μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  exact memLp_const 1

def unit (dom : Domain Ω Γ) : Scalar Ω := (one_mem dom).toLp _

theorem unit_ae (dom : Domain Ω Γ) : ∀ᵐ y ∂μ, unit dom y = 1 := (one_mem dom).coeFn_toLp

theorem unit_sq (dom : Domain Ω Γ) : ‖unit dom‖^2 = volume.real Ω := by
  rw [Lp.norm_sq_eq_integral_norm_sq]
  calc
    _ = ∫ _ in Ω, (1:ℝ) := by
      apply integral_congr_ae
      filter_upwards [unit_ae dom] with y hy
      simp only [hy,norm_one,one_pow]
    _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]

theorem unit_ne (dom : Domain Ω Γ) : unit dom ≠ 0 := by
  have hv : 0 < volume.real Ω := ENNReal.toReal_pos
    (dom.isOpen.measure_pos volume dom.nonempty).ne' dom.bounded.measure_lt_top.ne
  rw [← unit_sq dom] at hv
  intro h
  simp only [h,norm_zero,sq,zero_mul,lt_self_iff_false] at hv

theorem average_kernel (dom : Domain Ω Γ) (q : Scalar Ω) :
    ∀ᵐ x ∂μ, average (unit dom) q x = (volume.real Ω)⁻¹ * ∫ y in Ω, q y := by
  have hp : ⟪unit dom,q⟫_ℝ = ∫ y in Ω, q y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [unit_ae dom] with y hy
    simp [hy]
  rw [average,hp,unit_sq]
  filter_upwards [unit_ae dom,Lp.coeFn_smul ((∫ y in Ω, q y) / volume.real Ω)
    (unit dom)] with x hx he
  rw [he,Pi.smul_apply,hx,smul_eq_mul,mul_one,div_eq_inv_mul]

/-- Applied to any compact family of velocities and forces. Each step of
the scheme is either a free Navier–Stokes solution with the given force
or the exact constant kernel. The number of steps is common to all data. -/
theorem exact_averages (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    {D : Set (Solenoidal Ω × Drive Ω b)} (hc : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Scalar Ω →L[ℝ] H Ω, Poisson B ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ p ∈ D,
      (∃ z, Experiment ν a b n p.1.val (⇑p.2) (unit dom) B z) ∧
        ∀ z, Experiment ν a b n p.1.val (⇑p.2) (unit dom) B z → ‖z (b-a)‖ < ε := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn
    (continuous_subtype_val.comp continuous_fst).continuousOn
  obtain ⟨B,hB,h⟩ := uniform_reset dom hν ha hab (unit_ae dom) (unit_ne dom)
    (hc.image continuous_snd) R hε
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn.1,fun p hp => hn.2 p.2 (mem_image_of_mem _ hp) _ p.1.property (hR p hp)⟩

end SingleControl.Reset
