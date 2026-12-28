module
public import Planar.InteriorProof.TransportEnergy
public import Boundary.GradientSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The constant mode has unbounded Dirichlet energy

An explicit spectral proof of the compactness step in the reset lemma.
The constants cannot be nonzero elements of the zero-trace space.
-/

@[expose] public noncomputable section
namespace SingleControl.Reset

open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Passage
open scoped Topology InnerProductSpace

variable {Ω : Set Plane} {e z : Scalar Ω} {G : H Ω}
local notation "μ" => volume.restrict Ω

theorem no_constant (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : DirichletGraph e G) {c : ℝ} (he : ∀ᵐ x ∂μ, e x = c) : e = 0 := by
  have h₀ (q : TestSpace Ω) : ⟪G,testGrad Ω q⟫_ℝ = 0 := by
    rw [lap_pairing q hg,neg_eq_zero,L2.inner_def]
    obtain ⟨hs,hk,hq,_⟩ := representative_represents q
    let p : Four := ⟨c,0,0,0⟩
    calc
      _ = ∫ x in Ω, p.eval x * planarLap (representative Ω q) x := by
        apply integral_congr_ae
        filter_upwards [he,lap_ae q] with x hx hy
        simp [hx,hy,p,Four.eval,mul_comm]
      _ = ∫ x, p.eval x * planarLap (representative Ω q) x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hq (planarLap_support _ ht))),mul_zero]
      _ = 0 := by rw [integral_four_lap p hs hk]; simp [p]
  obtain ⟨q,hq,hg'⟩ := hg
  have hv : G = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact tendsto_nhds_unique ((tendsto_const_nhds (x := G)).inner (𝕜 := ℝ) hg')
      (tendsto_const_nhds.congr fun i => (h₀ (q i)).symm)
  obtain ⟨C,_,hC⟩ := test_poincare ho hb
  have hu := le_of_tendsto_of_tendsto' hq.norm (hg'.norm.const_mul C) (fun i => hC (q i))
  simpa [hv] using hu

def truncation (m : DirichletModes Ω) (F : Finset m.ι) (z : Scalar Ω) :=
  ∑ i ∈ F, ⟪m.e i,z⟫_ℝ • m.G i

theorem unbounded (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c : ℝ} (he : ∀ᵐ x ∂μ, e x = c) (hne : e ≠ 0)
    (m : DirichletModes Ω) (R : ℝ) : ∃ F, R < ‖truncation m F e‖ := by
  by_contra! h
  have hsum (F : Finset m.ι) : (∑ i ∈ F, m.l i * ⟪m.e i,e⟫_ℝ ^ 2) ≤ R ^ 2 := by
    rw [← m.gradient_sum_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h F) 2
  obtain ⟨G,hg,_⟩ := m.graph_of_weighted_bound hsum
  exact hne (no_constant ho hb hg he)

/-- The norm of the Poisson gradient is the negative Sobolev norm.
Finite-mode errors in the gradient are controlled by this weaker norm. -/
theorem projection_bound (m : DirichletModes Ω) (F : Finset m.ι)
    {ψ : Scalar Ω} {V : H Ω} (hv : WeakPoisson z ψ V) :
    ‖truncation m F z‖ ≤ (∑ i ∈ F, ‖m.G i‖ ^ 2) * ‖V‖ := by
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h := (m.weak i).graph.energy_test hv
  rw [norm_smul,Real.norm_eq_abs,← neg_neg ⟪m.e i,z⟫_ℝ,← h,abs_neg]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans_eq
    (by ring)

/-- A finite spectral observation gives the coefficient estimate.
The number of modes may depend on ε and Ω. -/
theorem constant_estimate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℝ} (he : ∀ᵐ x ∂μ, e x = a) (hne : e ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z G, DirichletGraph (Ω := Ω) z G →
      ∀ c : ℝ, ∀ ψ V, WeakPoisson (z - c • e) ψ V →
        ‖c • e‖ ≤ δ * ‖G‖ + C * ‖V‖ := by
  obtain ⟨m⟩ := dirichlet_modes ho hb
  obtain ⟨F,hF⟩ := unbounded ho hb he hne m (‖e‖ / δ)
  let K := ∑ i ∈ F, ‖m.G i‖ ^ 2
  have hk : 0 ≤ K := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨δ * K,mul_nonneg hd.le hk,?_⟩
  intro z G hg c ψ V hv
  have htr : c • truncation m F e = truncation m F z - truncation m F (z - c • e) := by
    simp only [truncation,inner_sub_right,real_inner_smul_right,sub_smul,
      Finset.sum_sub_distrib,Finset.smul_sum,smul_smul,sub_sub_cancel]
  have hm : ‖c • truncation m F e‖ ≤ ‖G‖ + K * ‖V‖ := by
    rw [htr]
    exact (norm_sub_le _ _).trans
      (add_le_add (m.gradient_sum_le hg F) (projection_bound m F hv))
  rw [norm_smul] at hm ⊢
  calc
    _ ≤ ‖c‖ * (‖truncation m F e‖ * δ) := by
      exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hF).le (norm_nonneg _)
    _ = δ * (‖c‖ * ‖truncation m F e‖) := by ring
    _ ≤ δ * (‖G‖ + K * ‖V‖) := mul_le_mul_of_nonneg_left hm hd.le
    _ = _ := by ring

/-- Section 12, interpolation modulo the constants. The estimate holds
simultaneously for every constant c and hence for the infimum. -/
theorem interpolation (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℝ} (he : ∀ᵐ x ∂μ, e x = a) (hne : e ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z G, DirichletGraph (Ω := Ω) z G →
      ∀ c : ℝ, ∀ ψ V, WeakPoisson (z - c • e) ψ V →
        ‖z‖ ≤ ε * ‖G‖ + C * ‖V‖ := by
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  obtain ⟨K,hK,hbound⟩ := constant_estimate ho hb he hne hd
  refine ⟨K+δ⁻¹,by positivity,?_⟩
  intro z G hg c ψ V hv
  by_cases hs : ‖z‖ ≤ δ * ‖G‖
  · exact (hs.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) (norm_nonneg _))).trans
      (le_add_of_nonneg_right (by positivity))
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) (lt_of_not_ge hs)
  have hh : ‖G‖ ≤ ‖z‖ * δ⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact le_of_not_ge hs)
  have hpair := hg.energy_test hv
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hpair
  have hsq : ‖z‖ ^ 2 ≤ ‖G‖ * ‖V‖ + ‖z‖ * ‖c • e‖ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm G V)).1,
      (abs_le.mp (abs_real_inner_le_norm z (c • e))).2]
  apply le_of_mul_le_mul_left _ hz
  rw [← sq]
  refine hsq.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hbound z G hg c ψ V hv) hz.le)).trans ?_
  nth_rw 1 [show ε = δ+δ from (add_halves ε).symm]
  linarith only [mul_nonneg (mul_nonneg hz.le hd.le) (norm_nonneg G)]

end SingleControl.Reset
