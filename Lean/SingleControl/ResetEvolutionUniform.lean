module
public import SingleControl.ResetEvolutionEnergy

/-! # Uniform estimates for the exact averaging mesh -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {R C : ℝ}

def FluxEstimate (Ω : Set Plane) (ν R C : ℝ) :=
  ∀ {δ : ℝ} {q : Scalar Ω} {F : ℝ → H Ω}, ∀ p : Step ν δ F q,
    MemLp F 2 (volume.restrict (Icc 0 δ)) → 0 < δ → ‖q‖^2 + ν⁻¹ * cost F 0 δ ≤ R →
    cost (fun t => curlFlux ν (p.velocity.w t) (p.path.G t) (F t)) 0 δ ≤
      C * (δ + cost p.path.G 0 δ + cost F 0 δ)

theorem flux_control (dom : Domain Ω Γ) (hν : 0 < ν) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ FluxEstimate Ω ν R C := by
  obtain ⟨C,hC,h⟩ := derivative_estimate dom ν hR
  refine ⟨C,hC,?_⟩
  intro δ q F p hf hd hq
  have he := h p.path hf hd.le (fun _ ht => (p.control dom hν hf ht).trans hq)
  simp only [cost,integral_Icc_eq_integral_Ioo] at he ⊢
  exact he

theorem Step.deviation (p : Step ν δ F q) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ)))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 δ ≤ R) (hC : 0 ≤ C) (hc : FluxEstimate Ω ν R C)
    (ht : t ∈ Icc 0 δ) :
    ‖B (p.path.z t - p.path.z 0)‖^2 ≤ δ * (C * (δ + R/ν + R*ν)) := by
  obtain ⟨ψ,hp⟩ := hB (p.path.z t - p.path.z 0)
  have h := flux_increment p.path.equation p.path.flux ht hp
  rw [integral_Icc_eq_integral_Ioo] at h
  have hF : cost F 0 δ ≤ R*ν := by
    rw [mul_comm R,← inv_mul_le_iff₀ hν]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hq
  have hG : cost p.path.G 0 δ ≤ R/ν := by
    rw [le_div_iff₀ hν,mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((p.energy dom hν hf (right_mem_Icc.mpr hd.le)).trans hq)
  exact h.trans (mul_le_mul ht.2 ((hc p hf hd hq).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right hG _) hF) hC)) (integral_nonneg fun _ => sq_nonneg _) hd.le)

theorem Mesh.local_budget (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 (b+δ))))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 (b+δ) ≤ R) :
    ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R ∧
    ‖average e (z b)‖^2 + ν⁻¹ * cost (fun t => F (b+t)) 0 δ ≤ R := by
  have hb := hd.le.trans (h.length hd)
  have h' := hf.mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))
  rw [cost_add hb (le_add_of_nonneg_right hd.le) hf] at hq
  rw [cost_shift F b hd.le,add_zero]
  exact ⟨by linarith only [hq,mul_nonneg (inv_nonneg.mpr hν.le) (cost_nonneg F b (b+δ))],
    by linarith only [hq,h.bound dom hν hd hB h',
      pow_le_pow_left₀ (norm_nonneg _) (average_le e (z b)) 2]⟩

theorem Mesh.deviation (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R) (hC : 0 ≤ C) (hc : FluxEstimate Ω ν R C)
    (h₀ : ‖B‖^2 * R ≤ M) (h₁ : C * (δ + R/ν + R*ν) ≤ M) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 b), ‖V t‖^2 ≤ if t < δ then M else δ*M := by
  induction h with
  | first p =>
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ite_eq_left ht.2]
    refine (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left
      ((p.control dom hν hf (Ioo_subset_Icc_self ht)).trans hq) (sq_nonneg _)).trans h₀
  | @next b z G V prior p ih =>
    have hb := hd.le.trans (prior.length hd)
    have h' := hf.mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))
    obtain ⟨hprior,hp⟩ := prior.local_budget dom hν hd hB hf hq
    rw [Free.split_measure hb (le_add_of_nonneg_right hd.le),ae_add_measure_iff]
    constructor
    · filter_upwards [ih h' hprior,ae_restrict_mem measurableSet_Ioo] with t he ht
      rwa [stitch_left _ _ ht.2.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [stitch_right _ _ ht.1,ite_eq_right ((prior.length hd).trans ht.1.le).not_gt]
      exact (p.deviation dom hν hd hB (shift_mem hb hd.le hf) hp hC hc
        (show t-b ∈ Icc 0 δ from ⟨sub_nonneg.mpr ht.1.le,by linarith [ht.2]⟩)).trans
          (mul_le_mul_of_nonneg_left h₁ hd.le)

theorem Mesh.dissipation (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R) : cost G 0 b ≤ R/ν := by
  rw [le_div_iff₀ hν,mul_comm]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((h.energy dom hν hd hB hf).trans hq)

end SingleControl.Reset
