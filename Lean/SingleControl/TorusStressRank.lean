module
public import SingleControl.TorusStress

/-! # Dimension bound for the quotient of local tests -/

@[expose] public noncomputable section
namespace SingleControl.LocalMoments
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts WallEvolution
open TwoDisk (Supported)
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ D : Set Plane} {z : Plane} {r : ℝ}

/-- The moment integral and the Hilbert pairing give the same scalar. -/
theorem pairing (dom : Domain Ω Γ) (p : Four) (f : Scalar Ω) :
    ∫ x in Ω, p.eval x * f x = ⟪p.scalar dom,f⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.coe_scalar dom] with x hx
  rw [Real.inner_apply,hx,mul_comm]

def classes (M : Submodule ℝ (Scalar Ω)) (D : Set Plane) :=
  (M.mkQ.domRestrict (patchTests Ω D)).range

/-- Factorization through the four moments in the quotient by M.
This also proves the bound when the quotient is not Hausdorff. -/
theorem rank (dom : Domain Ω Γ) (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω)
    (M : Submodule ℝ (Scalar Ω))
    (h : ∀ f ∈ patchTests Ω D, (∀ p : Four, (∫ x in Ω, p.eval x * f x) = 0) → f ∈ M) :
    (∃ L : MomentVector →ₗ[ℝ] (Scalar Ω ⧸ M),
      ∀ f ∈ patchTests Ω D, M.mkQ f = L (fourMoments dom f)) ∧
      Module.Finite ℝ (classes M D) ∧ Module.finrank ℝ (classes M D) ≤ 4 := by
  obtain ⟨S,hS⟩ := match_four_moments dom ho hi hn
  let L := (M.mkQ.domRestrict (patchTests Ω D)).comp S
  have he (f : Scalar Ω) (hf : f ∈ patchTests Ω D) : M.mkQ f = L (fourMoments dom f) := by
    let g := S (fourMoments dom f)
    apply (Submodule.Quotient.eq M).mpr
    apply h _ ((patchTests Ω D).sub_mem hf g.property)
    intro p
    rw [pairing dom,inner_sub_right,hS f p,sub_self]
  have hl : classes M D ≤ L.range := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,(he _ f.property).symm⟩
  refine ⟨⟨L,he⟩,Module.Finite.of_injective (Submodule.inclusion hl)
    (Submodule.inclusion_injective hl),(Submodule.finrank_mono hl).trans ?_⟩
  simpa [MomentVector,Module.finrank_prod] using L.finrank_range_le

theorem bounded_rank (dom : Domain Ω Γ) (hr : 0 < r) (hi : disk z r ⊆ Ω)
    {E : Submodule ℝ (X Ω)} (hc : IsClosed (E : Set (X Ω)))
    (h : LocalConvections E (disk z r)) :
    let M := E.map (curl Ω).toLinearMap
    Module.Finite ℝ (classes M (disk z r)) ∧ Module.finrank ℝ (classes M (disk z r)) ≤ 4 :=
  (rank dom (disk_open _ _) (disk_nonempty _ hr) hi (E.map (curl Ω).toLinearMap)
    ((TwoDisk.lemma_6_1 dom hr hi hc).mp h)).2

open TorusStress
open FlowAnalysis.TorusSobolev (Sobolev)

theorem periodic_rank {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
    (hm : m ≤ 1) (hr : 0 < r) (hs : 2*r < 1)
    (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) (h : Convections E (disk z r)) :
    let M := admissible (flat z hr hs) hm E
    Module.Finite ℝ (classes M (disk z r)) ∧ Module.finrank ℝ (classes M (disk z r)) ≤ 4 := by
  obtain ⟨h₁,h₂,_⟩ := local_stresses hm hr hs hc z
  have hm' := h₂.mp (h₁.mp h)
  exact (rank (auxiliary_domain z hr) (disk_open _ _) (disk_nonempty z hr) Subset.rfl (admissible (flat z hr hs) hm E)
    (fun f hf => hm' f (by obtain ⟨g,hg,_⟩ := hf; exact ⟨g,hg⟩))).2

end SingleControl.LocalMoments
