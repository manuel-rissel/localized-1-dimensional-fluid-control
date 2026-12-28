module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicLogarithmicPotential
public import FlowAnalysis.PhysicalStress

@[expose] public section

/-!
# Localized zero-mean vector tests detect the actual periodic Hessian

The scalar detection theorem for the constructed periodic potential is
transported by the actual measure-preserving reflection y ↦ x-y.  A
coordinate direction turns the reflected scalar test into a compact
smooth vector field with both genuine component means zero.  Symmetry of
the actual second Fréchet derivative changes the detected Hessian column
into the Hessian applied to this vector test.

All integral pairings below are genuine integrable functions.  The final
conclusions concern the actual Hessian integral; identifying it with a
point value of the Leray projection is a separate representation theorem.
-/

noncomputable section

namespace FlowAnalysis.GreenKernelDetection

open Set Filter MeasureTheory
open scoped Topology
open Periodization PuncturedLattice GreenPotentialAnalytic GreenHessianSingularity
open PeriodicLogarithmicPotential

abbrev Plane := ℝ × ℝ

theorem hessianColumn_zero (G : Plane → ℝ) (p : Plane) :
    hessianColumn G p 0 = 0 := by
  simp [hessianColumn]

/-- Pairing the coordinate Hessian column is the genuine bilinear second
Fréchet derivative, with no choice of Hilbert norm on the product plane. -/
theorem dot_hessianColumn {G : Plane → ℝ} {p : Plane}
    (hG : ContDiffAt ℝ 2 G p) (e d : Plane) :
    GreenLogarithm.dot e (hessianColumn G p d) =
      fderiv ℝ (fderiv ℝ G) p e d := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := congrArg (fun A : Plane →L[ℝ] ℝ => A d)
    (PhysicalStress.clm_apply_coordinates (fderiv ℝ (fderiv ℝ G) p) e)
  simpa [GreenLogarithm.dot, hessianColumn,
    fderiv_clm_apply hd (differentiableAt_const d)] using he.symm

/-- Schwarz symmetry is derived from actual C2 regularity. -/
theorem dot_hessianColumn_symm {G : Plane → ℝ} {p : Plane}
    (hG : ContDiffAt ℝ 2 G p) (e d : Plane) :
    GreenLogarithm.dot e (hessianColumn G p d) =
      GreenLogarithm.dot d (hessianColumn G p e) := by
  rw [dot_hessianColumn hG, dot_hessianColumn hG]
  exact hG.isSymmSndFDerivAt (by simp) e d

theorem dot_hessianColumn_smul {G : Plane → ℝ} {p : Plane}
    (hG : ContDiffAt ℝ 2 G p) (e d : Plane) (a : ℝ) :
    GreenLogarithm.dot e (hessianColumn G p (a • d)) =
      a * GreenLogarithm.dot d (hessianColumn G p e) := by
  rw [dot_hessianColumn hG, map_smul, smul_eq_mul,
    ← dot_hessianColumn hG, dot_hessianColumn_symm hG]

/-- A reflected scalar test keeps compact support, smoothness, and the
precise open-region support condition. -/
theorem reflected_isTest (x : Plane) {O : Set Plane} {φ : Plane → ℝ}
    (hφ : ZeroMeanTests.IsTest ((fun p : Plane => x - p) ⁻¹' O) φ) :
    ZeroMeanTests.IsTest O (fun y => φ (x - y)) := by
  refine ⟨hφ.1.comp (contDiff_const.sub contDiff_id),
    hφ.2.1.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
  have hs : tsupport (fun y => φ (x - y)) ⊆
      (fun y : Plane => x - y) ⁻¹' tsupport φ := by
    apply closure_minimal _
      ((isClosed_tsupport φ).preimage (continuous_const.sub continuous_id))
    intro y hy
    exact subset_tsupport φ hy
  intro y hy
  have h := hφ.2.2 (hs hy)
  simpa only [mem_preimage, sub_sub_self] using h

theorem integral_reflected (x : Plane) (φ : Plane → ℝ) :
    (∫ y, φ (x - y)) = ∫ p, φ p :=
  integral_sub_left_eq_self φ volume x

theorem potential_contDiffAt_of_offPoles {p : Plane} (hp : p ∈ offPoles 1 0) :
    ContDiffAt ℝ 2 potential p :=
  (potential_contDiffOn.of_le (by norm_cast)).contDiffAt
    ((offPoles_isOpen (by norm_num : (1 : ℝ) ≠ 0) 0).mem_nhds hp)

theorem reflected_hessian_pairing_continuousOn (x e d : Plane) {O : Set Plane}
    (hOoff : O ⊆ {y | x - y ∈ offPoles 1 0}) :
    ContinuousOn (fun y => GreenLogarithm.dot d (hessianColumn potential (x - y) e)) O := by
  have hh : ContinuousOn (fun y => hessianColumn potential (x - y) e) O :=
    (potential_hessian_analytic e).continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn hOoff
  exact (continuousOn_const.mul hh.fst).add (continuousOn_const.mul hh.snd)

/-- The formula is valid everywhere, including lattice differences where
the compact test is zero; no regularity is asserted at a pole. -/
theorem hessian_smul_test_pairing (x e d : Plane) {O : Set Plane}
    (hOoff : O ⊆ {y | x - y ∈ offPoles 1 0})
    {ψ : Plane → ℝ} (hψ : ZeroMeanTests.IsTest O ψ) (y : Plane) :
    GreenLogarithm.dot e (hessianColumn potential (x - y) (ψ y • d)) =
      ψ y * GreenLogarithm.dot d (hessianColumn potential (x - y) e) := by
  by_cases hy : ψ y = 0
  · simp [hy, hessianColumn_zero, GreenLogarithm.dot]
  · exact dot_hessianColumn_smul
      (potential_contDiffAt_of_offPoles (hOoff (hψ.2.2 (subset_tsupport ψ hy)))) e d _

theorem hessian_smul_test_pairing_integrable (x e d : Plane) {O : Set Plane}
    (hO : IsOpen O) (hOoff : O ⊆ {y | x - y ∈ offPoles 1 0})
    {ψ : Plane → ℝ} (hψ : ZeroMeanTests.IsTest O ψ) :
    Integrable (fun y => GreenLogarithm.dot e
      (hessianColumn potential (x - y) (ψ y • d))) := by
  simp_rw [hessian_smul_test_pairing x e d hOoff hψ]
  exact ZeroMeanTests.integrable_test_mul hO
    (reflected_hessian_pairing_continuousOn x e d hOoff) hψ

theorem hessian_smul_test_integrable (x d : Plane) {O : Set Plane}
    (hO : IsOpen O) (hOoff : O ⊆ {y | x - y ∈ offPoles 1 0})
    {ψ : Plane → ℝ} (hψ : ZeroMeanTests.IsTest O ψ) :
    Integrable (fun y => hessianColumn potential (x - y) (ψ y • d)) := by
  have h₁ := hessian_smul_test_pairing_integrable x (1, 0) d hO hOoff hψ
  have h₂ := hessian_smul_test_pairing_integrable x (0, 1) d hO hOoff hψ
  simpa only [GreenLogarithm.dot, one_mul, zero_mul, add_zero, zero_add,
    Prod.mk.eta] using h₁.prodMk h₂

/-- Every nonzero direction detects a genuine compact smooth vector test
with zero component means in the prescribed open physical region. -/
theorem exists_zero_mean_vector_test_detecting_hessian (x : Plane)
    {O : Set Plane} (hO : IsOpen O) (hne : O.Nonempty)
    (hOoff : O ⊆ {y | x - y ∈ offPoles 1 0}) {e : Plane} (he : e ≠ 0) :
    ∃ h : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      tsupport h ⊆ O ∧ (∫ y, (h y).1) = 0 ∧ (∫ y, (h y).2) = 0 ∧
      Integrable (fun y => hessianColumn potential (x - y) (h y)) ∧
      (∫ y, GreenLogarithm.dot e (hessianColumn potential (x - y) (h y))) ≠ 0 := by
  let D : Set Plane := (fun p : Plane => x - p) ⁻¹' O
  have hD : IsOpen D := hO.preimage (continuous_const.sub continuous_id)
  have hDne : D.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨x - y, by simpa only [D, mem_preimage, sub_sub_self] using hy⟩
  have hDoff : D ⊆ offPoles 1 0 := by
    intro p hp
    simpa only [mem_ofPred_eq, sub_sub_self] using hOoff hp
  obtain ⟨φ, hφ, hzero, hdetect⟩ :=
    potential_hessian_test_detection hD hDne hDoff he
  obtain ⟨d, hd⟩ : ∃ d : Plane,
      (∫ p, φ p * GreenLogarithm.dot d (hessianColumn potential p e)) ≠ 0 := by
    rcases hdetect with h₁ | h₂
    · exact ⟨(1, 0), by simpa only [GreenLogarithm.dot, one_mul, zero_mul, add_zero] using h₁⟩
    · exact ⟨(0, 1), by simpa only [GreenLogarithm.dot, one_mul, zero_mul, zero_add] using h₂⟩
  let ψ : Plane → ℝ := fun y => φ (x - y)
  have hψ : ZeroMeanTests.IsTest O ψ := reflected_isTest x hφ
  have hψzero : (∫ y, ψ y) = 0 := (integral_reflected x φ).trans hzero
  refine ⟨fun y => ψ y • d, hψ.1.smul contDiff_const, hψ.2.1.smul_right,
    (tsupport_smul_subset_left ψ (fun _ => d)).trans hψ.2.2, ?_, ?_,
    hessian_smul_test_integrable x d hO hOoff hψ, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul, integral_mul_const, hψzero, zero_mul]
  · simp only [Prod.smul_snd, smul_eq_mul, integral_mul_const, hψzero, zero_mul]
  · simp_rw [hessian_smul_test_pairing x e d hOoff hψ]
    have hr := integral_reflected x
      (fun p => φ p * GreenLogarithm.dot d (hessianColumn potential p e))
    change (∫ y, φ (x - y) * GreenLogarithm.dot d
      (hessianColumn potential (x - y) e)) ≠ 0
    exact hr.trans_ne hd

/-- The nonzero scalar pairing also detects the actual vector-valued
Bochner integral, whose integrability is part of the construction. -/
theorem exists_zero_mean_vector_test_hessian_integral (x : Plane)
    {O : Set Plane} (hO : IsOpen O) (hne : O.Nonempty)
    (hOoff : O ⊆ {y | x - y ∈ offPoles 1 0}) {e : Plane} (he : e ≠ 0) :
    ∃ h : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      tsupport h ⊆ O ∧ (∫ y, (h y).1) = 0 ∧ (∫ y, (h y).2) = 0 ∧
      Integrable (fun y => hessianColumn potential (x - y) (h y)) ∧
      GreenLogarithm.dot e (∫ y, hessianColumn potential (x - y) (h y)) ≠ 0 := by
  obtain ⟨h, hh, hc, hs, hz₁, hz₂, hi, hn⟩ :=
    exists_zero_mean_vector_test_detecting_hessian x hO hne hOoff he
  refine ⟨h, hh, hc, hs, hz₁, hz₂, hi, ?_⟩
  let L : Plane →L[ℝ] ℝ :=
    e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL (v : Plane) : L v = GreenLogarithm.dot e v := rfl
  have heq := L.integral_comp_comm hi
  simp only [hL] at heq
  exact heq.symm.trans_ne hn

end FlowAnalysis.GreenKernelDetection
