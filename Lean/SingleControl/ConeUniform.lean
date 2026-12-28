module
public import SingleControl.ConeTime
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # A single positive list for a compact family of corrections -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology
open scoped ENNReal
set_option maxHeartbeats 800000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {S : Set X} {ε : ℝ}

/-- Approximate a continuous family in the closed cone with one list
of generators and nonnegative continuous coefficients. -/
theorem ClosedCone.uniform {F : K → X} (hc : Continuous F)
    (hf : ∀ p, F p ∈ (generated S).carrier) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → X) (c : Fin m → C(K,ℝ)), (∀ i, u i ∈ S) ∧
      (∀ i p, 0 ≤ c i p) ∧ ∀ p, ‖F p - ∑ i, c i p • u i‖ < ε := by
  classical
  let U : ↥(sums S) → Set K := fun d => F ⁻¹' Metric.ball d.val (ε/2)
  have hU (d) : IsOpen (U d) := Metric.isOpen_ball.preimage hc
  have hcover : univ ⊆ ⋃ d, U d := by
    intro p _
    have h := hf p
    rw [generated_eq] at h
    obtain ⟨v,hv,he⟩ := Metric.mem_closure_iff.mp h _ (half_pos hε)
    exact mem_iUnion_of_mem ⟨v,hv⟩ he
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hs' : univ ⊆ ⋃ d : s, U d.val := by
    intro p hp
    obtain ⟨d,hd⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hds,he⟩ := mem_iUnion.mp hd
    exact mem_iUnion_of_mem ⟨d,hds⟩ he
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun d : s => U d.val) (fun d => hU d.val) (locallyFinite_of_finite _) hs'
  have hb (p : K) : ‖F p - ∑ d : s, ρ d p • d.val.val‖ < ε := by
    have hsum : ∑ d : s, ρ d p = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ p)
    have he : F p - ∑ d : s, ρ d p • d.val.val =
        ∑ d : s, ρ d p • (F p - d.val.val) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]
    rw [he]
    calc
      _ ≤ ∑ d : s, ‖ρ d p • (F p - d.val.val)‖ := norm_sum_le _ _
      _ ≤ ∑ d : s, ρ d p * (ε/2) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hz : ρ d p = 0
        · simp [hz]
        have hm : p ∈ U d.val := hρ d (subset_tsupport _ hz)
        have hd : ‖F p - d.val.val‖ < ε/2 := by
          simpa only [U,mem_preimage,Metric.mem_ball,dist_eq_norm] using hm
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg d p)]
        exact mul_le_mul_of_nonneg_left hd.le (ρ.nonneg d p)
      _ = ε/2 := by rw [← Finset.sum_mul,hsum,one_mul]
      _ < ε := half_lt_self hε
  choose n u c hu hc' he using fun d : s => d.val.property
  let J := Σ d : s, Fin (n d)
  let e := (Fintype.equivFin J).symm
  let x (j : J) := u j.1 j.2
  let a (j : J) : C(K,ℝ) := ρ j.1 * ContinuousMap.const K (c j.1 j.2)
  refine ⟨Fintype.card J,x ∘ e,a ∘ e,fun i => hu _ _,fun i p =>
    mul_nonneg (ρ.nonneg _ _) (hc' _ _),fun p => ?_⟩
  have he' : (∑ i, a (e i) p • x (e i)) = ∑ d : s, ρ d p • d.val.val := by
    rw [e.sum_comp (fun j => a j p • x j), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro d _
    rw [he d,Finset.smul_sum]
    simp only [x,a,ContinuousMap.mul_apply,ContinuousMap.const_apply,smul_smul]
  change ‖F p - ∑ i, a (e i) p • x (e i)‖ < ε
  rw [he']
  exact hb p

namespace Time
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {U : Set ℝ}

/-- The same spatial generators work over the whole compact family. Time
coefficients have common compact support inside the specified open window.
Every time derivative depends jointly continuously on parameter and time. -/
theorem uniform {F : K → Lp X 2 ν} (hc : Continuous F)
    (hf : ∀ p, ∀ᵐ t ∂ν, F p t ∈ (ClosedCone.generated S).carrier)
    (hU : IsOpen U) (hu : ∀ᵐ t ∂ν, t ∈ U) (hε : 0 < ε) :
    ∃ (m : ℕ) (x : Fin m → X) (g : K → Fin m → ℝ → ℝ) (G : ℝ)
      (B : Set ℝ) (V : K → Lp X 2 ν),
      (∀ j, x j ∈ S) ∧ 0 ≤ G ∧ IsCompact B ∧ B ⊆ U ∧
      (∀ p j t, g p j t ∈ Icc 0 G) ∧
      (∀ p j, ContDiff ℝ (⊤ : ℕ∞) (g p j)) ∧ (∀ p j, tsupport (g p j) ⊆ B) ∧
      (∀ j k, Continuous (fun z : K × ℝ => iteratedDeriv k (g z.1 j) z.2)) ∧
      Continuous V ∧ (∀ p, ‖F p - V p‖ < ε) ∧
      ∀ p, ⇑(V p) =ᵐ[ν] fun t => ∑ j, g p j t • x j := by
  classical
  obtain ⟨m,u,c,hat,hc',he⟩ := ClosedCone.uniform hc (fun p => dense hU hu (hf p)) hε
  choose x hx v hv hv' hvk hvs hve using hat
  let g (p : K) (j : Fin m) (t : ℝ) := c j p * v j t
  let V (p : K) := ∑ j, c j p • u j
  let G := ∑ j, ‖c j‖
  refine ⟨m,x,g,G,⋃ j, tsupport (v j),V,hx,Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    isCompact_iUnion hvk,iUnion_subset hvs,?_,?_,?_,?_,?_,he,?_⟩
  · intro p j t
    have h : c j p ≤ G := (le_abs_self (c j p)).trans ((ContinuousMap.norm_coe_le_norm
      (c j) p).trans (Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ j)))
    exact ⟨mul_nonneg (hc' j p) (hv' j t).1,
      (mul_le_of_le_one_right (hc' j p) (hv' j t).2).trans h⟩
  · exact fun p j => contDiff_const.mul (hv j)
  · intro p j
    exact tsupport_mul_subset_right.trans (subset_iUnion (fun i => tsupport (v i)) j)
  · intro j k
    simp_rw [g,iteratedDeriv_const_mul_field]
    exact ((c j).continuous.comp continuous_fst).mul
      (((hv j).continuous_iteratedDeriv k (by simp)).comp continuous_snd)
  · exact continuous_finsetSum _ (fun i _ => (c i).continuous.smul continuous_const)
  · intro p
    have hs (j) := Lp.coeFn_smul (c j p) (u j)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j p • u j),
      ae_all_iff.mpr hs,ae_all_iff.mpr hve] with t h₁ h₂ h₃
    unfold V
    rw [h₁,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [h₂ j,Pi.smul_apply,h₃ j,smul_smul]

end Time
end SingleControl.Cone
