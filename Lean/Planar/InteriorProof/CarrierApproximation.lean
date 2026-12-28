module

public import Planar.InteriorProof.Carriers

/-! # A dense class for the material derivative -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] [CompactSpace K] {S ε : ℝ} {dom : Domain Ω Γ}
  {Y : Motion Ω}

/-- Use an ambient partition of unity so that time coefficients and their
primitives are defined on the full real line, including both endpoints. -/
theorem Rich.approx (hp : Rich dom Y S) {f : ℝ × K → Scalar Ω}
    (hf : Continuous f) (hε : 0 < ε) :
    ∃ s : Finset (Carrier dom Y S), ∃ a : s → C(ℝ × K,ℝ), ∀ u ∈ Icc 0 S, ∀ k,
      ‖(∑ i : s, a i (u,k) • (i.val.val.q u).1) - f (u,k)‖ ≤ ε := by
  classical
  let I := Icc 0 S ×ˢ (univ : Set K)
  have hi : IsCompact I := isCompact_Icc.prod isCompact_univ
  let U (P : Carrier dom Y S) := {x : ℝ × K | dist (f x) (P.val.q x.1).1 < ε}
  have ho (P) : IsOpen (U P) :=
    isOpen_lt (hf.dist (P.val.cont.comp continuous_fst).fst) continuous_const
  have hcover : I ⊆ ⋃ P, U P := by
    intro x hx
    obtain ⟨_,⟨P,rfl⟩,hP⟩ := Metric.mem_closure_iff.mp (hp x.1 hx.1 (f x)) ε hε
    exact mem_iUnion_of_mem P hP
  obtain ⟨s,hs⟩ := hi.elim_finite_subcover U ho hcover
  have hcover' : I ⊆ ⋃ P : s, U P.val := by
    intro x hx
    obtain ⟨P,hP⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hPs,hP'⟩ := mem_iUnion.mp hP
    exact mem_iUnion_of_mem ⟨P,hPs⟩ hP'
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite hi.isClosed
    (fun P : s => U P.val) (fun i => ho _) (locallyFinite_of_finite _) hcover'
  refine ⟨s,fun i => ρ i,fun u hu k => ?_⟩
  have hsum : ∑ i : s, ρ i (u,k) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (show (u,k) ∈ I from ⟨hu,mem_univ _⟩)
  have he : (∑ i : s, ρ i (u,k) • (i.val.val.q u).1) - f (u,k) =
      ∑ i : s, ρ i (u,k) • ((i.val.val.q u).1 - f (u,k)) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : s, ρ i (u,k) * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz : ρ i (u,k) = 0
      · simp [hz]
      have hmem : (u,k) ∈ U i.val := hρ i (subset_tsupport _ hz)
      have hd : ‖(i.val.val.q u).1 - f (u,k)‖ < ε := by
        rw [← dist_eq_norm,dist_comm]
        exact hmem
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg _ _)]
      exact mul_le_mul_of_nonneg_left hd.le (ρ.nonneg _ _)
    _ = ε := by rw [← Finset.sum_mul,hsum,one_mul]

/-- Approximate an arbitrary continuous family of terminal curls. -/
theorem Rich.terminal (hp : Rich dom Y S) (hS : 0 ≤ S)
    {f : K → Scalar Ω} (hf : Continuous f) (hε : 0 < ε) :
    ∃ W : Curve Ω K, Good dom S W ∧ ∀ k, dist (W.q (S,k)).1 (f k) ≤ ε := by
  obtain ⟨s,a,ha⟩ := hp.approx (hf.comp (continuous_snd (X := ℝ))) hε
  let b : s → C(ℝ × K,ℝ) := fun i => ⟨fun x => a i (S,x.2),
    (a i).continuous.comp (continuous_const.prodMk continuous_snd)⟩
  have hd : ∀ i t k, HasDerivAt (fun u => b i (u,k)) ((0 : C(ℝ × K,ℝ)) (t,k)) t :=
    fun i t k => hasDerivAt_const t (a i (S,k))
  refine ⟨_,combine_good (fun i : s => i.val) b (fun _ => 0) hd,fun k => ?_⟩
  rw [dist_eq_norm]
  simp only [combine,Prod.fst_sum,Prod.smul_fst]
  exact ha S ⟨hS,le_rfl⟩ k

/-- A continuous source can be approximated arbitrarily closely by the
material derivative of a test family vanishing at the final time. -/
theorem Rich.primitive (hp : Rich dom Y S)
    {f : ℝ × K → Scalar Ω} (hf : Continuous f) (hε : 0 < ε) :
    ∃ W : Curve Ω K, Good dom S W ∧ (∀ k, (W.q (S,k)).1 = 0) ∧
      ∀ u ∈ Icc 0 S, ∀ k, ‖material Y W (u,k) - f (u,k)‖ ≤ ε := by
  obtain ⟨s,a,ha⟩ := hp.approx hf hε
  let P := fun i : s => i.val
  let b := fun i : s => Passage.primitive S (a i)
  have hd : ∀ i t k, HasDerivAt (fun u => b i (u,k)) (a i (t,k)) t :=
    fun i => primitive_deriv S (a i)
  refine ⟨_,combine_good P b a hd,?_,?_⟩
  · intro k
    simp only [combine,Prod.fst_sum,Prod.smul_fst,b,Passage.primitive,ContinuousMap.coe_mk,
      intervalIntegral.integral_same,zero_smul,Finset.sum_const_zero]
  · intro u hu k
    rw [combine_material P b a hd hu]
    exact ha _ hu k

end Planar.Interior.Passage
