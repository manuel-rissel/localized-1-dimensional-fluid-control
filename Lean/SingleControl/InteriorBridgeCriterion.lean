module
public import SingleControl.InteriorBridgePairing

/-! # The two finite-rank criteria for compact interior streams -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open scoped Topology ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

/-- The physical velocity quotient is pulled back to chart representatives.
Every relation used here is between fields of compactly supported streams. -/
def Streams (D : Set Plane) : Set (Field) :=
  {u | ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ D ∧ u = Extension.field f}

/-- Criterion (i) of the rank test. -/
def FiniteRank (O : Set Plane) (E : Submodule ℝ (Field)) : Prop :=
  ∃ p ρ, 0 < ρ ∧ closure (disk p ρ) ⊆ O ∧
    FiniteDimensional ℝ (Submodule.span ℝ (E.mkQ '' Streams (disk p ρ)))

theorem FiniteRank.many (h : FiniteRank O E) (a : Annuli) : Many O E a := by
  obtain ⟨p,ρ,hρ,hD,hfd⟩ := h
  intro hbad
  apply not_isMeagre_of_isOpen (disk_open p ρ) (disk_nonempty p hρ)
  apply hbad.mono
  intro y hy
  have hd := (mem_disk hρ).mp hy
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (a.small.eventually (gt_mem_nhds (sub_pos.mpr hd)))
  refine ⟨hD (subset_closure hy),N,?_⟩
  have hh : Submodule.span ℝ ((E.mkQ ∘ a.field y) '' Ici N) ≤
      Submodule.span ℝ (E.mkQ '' Streams (disk p ρ)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨_,⟨_,move_smooth (a.smooth i) y,move_compact (a.compact i) y,?_,rfl⟩,rfl⟩
    intro x hx
    have ht : x-y ∈ tsupport (a.ψ i) :=
      tsupport_comp_subset_preimage (a.ψ i) (continuous_id.sub continuous_const) hx
    have he : dist (euc x) (euc y) < a.R i := by
      simpa [dist_eq_norm,map_sub] using (a.shell i _ ht).2
    exact (mem_disk hρ).mpr ((dist_triangle _ _ _).trans_lt
      (lt_sub_iff_add_lt.mp (he.trans (hN i hi))))
  exact Module.Finite.of_injective (Submodule.inclusion hh) (Submodule.inclusion_injective hh)

end SingleControl.InteriorBridge.Scales
