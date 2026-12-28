module
public import SingleControl.TorusStressConvection
public import Mathlib.Topology.Baire.BaireMeasurable

/-! # Nonmeagre sets in the torus and their lifts to flat charts -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Topology
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open LocalTorusForcing (toTorus toTorus_surjective toTorus_continuous)
open PeriodicFlowTorus (toTorus_isOpenQuotientMap)
open Planar.Interior.Shifts (disk disk_open mem_disk disk_nonempty)
local notation "P" => (ℝ × ℝ)

/-- Coordinates are expressed in units of one period. Centres lie on the
physical quotient of period `2π`. -/
def centre (p : P) : Registry.Torus := PeriodGeometry.torusScale Registry.period_pos (toTorus p)

theorem centre_surjective : Function.Surjective centre :=
  (PeriodGeometry.torusScale Registry.period_pos).surjective.comp toTorus_surjective

theorem centre_continuous : Continuous centre :=
  (PeriodGeometry.torusScale Registry.period_pos).continuous.comp toTorus_continuous

theorem centre_open : IsOpenMap centre :=
  (PeriodGeometry.torusScale Registry.period_pos).isOpenMap.comp
    toTorus_isOpenQuotientMap.isOpenMap

theorem chart_embedding {O : Set P} (ho : Flat O) :
    IsOpenEmbedding (fun p : O => centre p.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (centre_continuous.comp continuous_subtype_val) ?_
    (centre_open.comp ho.isOpen.isOpenMap_subtype_val)
  intro p z he
  exact Subtype.ext (ho.inj p.property z.property
    ((PeriodGeometry.torusScale Registry.period_pos).injective he))

theorem chart_meagre_iff (A : Set Registry.Torus) {O : Set P} (ho : Flat O) :
    IsMeagre (A ∩ centre '' O) ↔ IsMeagre {y ∈ O | centre y ∈ A} := by
  constructor
  · intro h
    apply (h.preimage_of_isOpenMap centre_continuous centre_open).mono
    exact fun y hy => ⟨hy.2,y,hy.1,rfl⟩
  intro h
  have hm := h.preimage_of_isOpenMap continuous_subtype_val ho.isOpen.isOpenMap_subtype_val
  apply ((chart_embedding ho).isInducing.isMeagre_image hm).mono
  rintro _ ⟨hy,y,ho',rfl⟩
  exact ⟨⟨y,ho'⟩,⟨ho',hy⟩,rfl⟩

/-- Compactness gives a finite subcover by flat disks. No choice of chart
or of a uniform rank bound is included in the global hypothesis. -/
theorem nonmeagre_chart_iff (A : Set Registry.Torus) :
    ¬ IsMeagre A ↔ ∃ p : P, ¬ IsMeagre {y ∈ disk p (1/4) | centre y ∈ A} := by
  have ho (p : P) : Flat (disk p (1/4)) := TorusStress.flat p (by norm_num) (by norm_num)
  constructor
  · intro h
    let U (p : P) := centre '' disk p (1/4)
    have hc : (univ : Set Registry.Torus) ⊆ ⋃ p, U p := by
      intro q _
      obtain ⟨p,rfl⟩ := centre_surjective q
      apply mem_iUnion.mpr
      exact ⟨p,p,(mem_disk (by norm_num : (0:ℝ) < 1/4)).mpr (by simp),rfl⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
      (fun p => centre_open _ (disk_open _ _)) hc
    by_contra! hb
    apply h
    apply (isMeagre_biUnion s.finite_toSet.countable (f := fun p => A ∩ U p)
      (fun p _ => (chart_meagre_iff A (ho p)).mpr (hb p))).mono
    intro q hq
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (mem_univ q))
    obtain ⟨hps,hp'⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hps,hq,hp'⟩⟩
  rintro ⟨p,hp⟩ h
  exact hp ((chart_meagre_iff A (ho p)).mp (h.mono inter_subset_left))

end SingleControl.Theorems.Scales
