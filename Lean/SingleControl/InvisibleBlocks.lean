module
public import SingleControl.InvisibleSeries
public import Boundary.SpectralProjection

/-! # Spectral blocks at distinct Dirichlet eigenvalues -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

variable (m : DirichletModes Ω)

theorem finite_below (r : ℝ) : {i | m.l i ≤ r}.Finite := by
  have h := mem_cofinite.mp (m.escape.eventually (eventually_gt_atTop r))
  exact h.subset (fun _ hi => not_lt.mpr hi)

theorem finite_level (r : ℝ) : (m.l ⁻¹' {r}).Finite :=
  (finite_below m r).subset (fun _ hi => (show _ = r from hi).le)

def level (r : ℝ) := (finite_level m r).toFinset

@[simp] theorem level_mem {i : m.ι} {r : ℝ} : i ∈ level m r ↔ m.l i = r :=
  (finite_level m r).mem_toFinset

/-- Projection onto all modes at one eigenvalue, counting multiplicities once. -/
def block (r : ℝ) := m.scalarProjection (level m r)

theorem block_apply (r : ℝ) (z : Scalar Ω) :
    block m r z = ∑ i ∈ level m r, ⟪m.e i,z⟫_ℝ • m.e i :=
  m.scalarProjection_apply _ _

theorem block_sum (z : Scalar Ω) : HasSum (fun r => block m r z) z := by
  have h : HasSum (fun i => ⟪m.e i,z⟫_ℝ • m.e i) z := by
    simpa only [HilbertBasis.repr_apply_apply] using m.e.hasSum_repr z
  refine (h.tsum_fiberwise m.l).congr_fun ?_
  intro r
  let _ := (finite_level m r).fintype
  rw [block_apply,tsum_fintype]
  exact Finset.sum_subtype (level m r) (fun _ => (finite_level m r).mem_toFinset)
    (fun i => ⟪m.e i,z⟫_ℝ • m.e i)

theorem block_ne {r : ℝ} {z : Scalar Ω} (h : block m r z ≠ 0) : r ∈ range m.l := by
  by_contra hn
  have he : level m r = ∅ := Finset.eq_empty_of_forall_notMem
    (fun i hi => hn ⟨i,(level_mem m).mp hi⟩)
  exact h (by simp [block_apply,he])

theorem block_factor {z y : Scalar Ω} {g : ℝ → ℝ}
    (h : ∀ i, ⟪m.e i,z⟫_ℝ = g (m.l i) * ⟪m.e i,y⟫_ℝ) (r : ℝ) :
    block m r z = g r • block m r y := by
  rw [block_apply,block_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h,(level_mem m).mp hi,mul_smul]

theorem isolate (hν : 0 < ν) {z : Scalar Ω} (A : Scalar Ω →L[ℝ] ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ t ∈ Ioo 0 δ, ∃ y : Scalar Ω, A y = 0 ∧
      ∀ i, ⟪m.e i,y⟫_ℝ = Real.exp (-ν*m.l i*t) * ⟪m.e i,z⟫_ℝ) :
    ∀ r, A (block m r z) = 0 := by
  let b := fun r => A (block m r z)
  have h (r : ℝ) (hr : b r ≠ 0) : r ∈ range m.l :=
    block_ne m (z := z) (fun he => hr (by simp [b,he]))
  have hp (r : ℝ) (hr : b r ≠ 0) : 0 < r := by
    obtain ⟨i,rfl⟩ := h r hr
    exact m.pos i
  have hf (M : ℝ) : {r | b r ≠ 0 ∧ r ≤ M}.Finite := by
    apply ((finite_below m M).image m.l).subset
    intro r hr
    obtain ⟨i,hi⟩ := h r hr.1
    exact ⟨i,hi.le.trans hr.2,hi⟩
  apply series_unique hν ((block_sum m z).mapL A).summable hp hf hδ
  intro t ht
  obtain ⟨y,hy,hi⟩ := hz t ht
  have he := block_factor m (g := fun r => Real.exp (-ν*r*t)) hi
  simp only [series,← hy,← ((block_sum m y).mapL A).tsum_eq]
  apply tsum_congr
  intro r
  rw [he,map_smul,smul_eq_mul]

end SingleControl.Invisible
