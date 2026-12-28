module
public import SingleControl.ResetEvolutionThreshold
public import SingleControl.ForceTail

/-! # Uniform removal of incoming vorticity for exact averages -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {ε : ℝ}

abbrev Drive (Ω : Set Plane) (b : ℝ) := Lp (H Ω) 2 (volume.restrict (Icc (0:ℝ) b))

theorem full_cost (f : Drive Ω b) : cost (⇑f) 0 b = ‖f‖^2 := by
  rw [cost,Lp.norm_sq_eq_integral_norm_sq,integral_Icc_eq_integral_Ioo]

theorem compact_drive_tail (hb : 0 < b) {D : Set (Drive Ω b)} (hc : IsCompact D) (hε : 0 < ε) :
    ∃ d > 0, d ≤ b ∧ ∀ f ∈ D, cost (⇑f) (b-d) b ≤ ε := by
  suffices ∀ (μ : Measure ℝ), μ = volume.restrict (Ioo (0:ℝ) b) →
      ∀ E : Set (Lp (H Ω) 2 μ), IsCompact E →
      ∃ d > 0, d ≤ b ∧ ∀ f ∈ E, cost (⇑f) (b-d) b ≤ ε from
    this _ restrict_Ioo_eq_restrict_Icc.symm D hc
  rintro _ rfl E hE
  obtain ⟨d,hd,hdb,h⟩ := compact_tail hb hE hε
  exact ⟨d,hd,hdb,fun f hf => (h f hf).le⟩

/-- Exact averages at interior mesh points remove any uniformly bounded
incoming vorticity, uniformly on a compact family of body forces. -/
theorem ideal_reset (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (he : ∀ᵐ x ∂volume.restrict Ω, e x = a) (hne : e ≠ 0)
    {D : Set (Drive Ω b)} (hc : IsCompact D) (R : ℝ) (hε : 0 < ε) :
    ∃ B : Scalar Ω →L[ℝ] H Ω, Poisson B ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (f : Drive Ω b), f ∈ D → ∀ q : Scalar Ω, ‖q‖ ≤ R →
      (∃ z G V, Mesh ν (b/n) (⇑f) q e B b z G V) ∧
      ∀ z G V, Mesh ν (b/n) (⇑f) q e B b z G V → ‖z b‖ < ε := by
  obtain ⟨B,_,hB⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨d,hd,hdb,ht⟩ := compact_drive_tail hb hc (by positivity : 0 < ν * (ε^2/2))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  let M := R^2 + ν⁻¹ * K^2
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [ideal_mesh dom hν he hne hB hM hε hd hdb] with n hn
  refine ⟨hn.1,fun f hf q hq => hn.2 q f (Lp.memLp f) ?_ ?_⟩
  · rw [full_cost]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hq 2) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hK f hf) 2) (by positivity))
  · exact (inv_mul_le_iff₀ hν).mpr (ht f hf)

end SingleControl.Reset
