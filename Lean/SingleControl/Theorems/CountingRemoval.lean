module

public import SingleControl.Theorems.CountingLifts
public import ControlFoundations.DistributionLocal
public import FlowAnalysis.TestLocalization

/-! # Removing the exceptional lifts and testing on the entire plane -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open Planar.TorusCriterion Planar.Interior Shifts
open TorusSobolev (Sobolev)
open LocalTorusForcing (toTorus)
open KillingRigidity (localTests testOfSmoothCompact testOfSmoothCompact_apply)
open DistributionAffine (per)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {O S : Set P} {L : periodicL2 →L[ℝ] ℝ} {p : Four}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- A distribution coming from L² cannot have a point mass at an exceptional
lift. Its Riesz representative on any chart is determined almost everywhere
by the common polynomial on the regular neighborhoods. -/
theorem remove_lifts (ho : Flat O) (hs : S.Countable)
    (h : ∀ x ∉ S, ∃ D : Set P, x ∈ D ∧ IsOpen D ∧ Density L D p.eval) :
    Density L O p.eval := by
  let f := O.indicator ⇑(chartDual ho L)
  have h₀ := chart_density ho L
  apply h₀.congr
  have hnear (x : ↥(O \ S)) :
      ∃ D : Set P, x.val ∈ D ∧ IsOpen D ∧ f =ᵐ[volume.restrict D] p.eval := by
    obtain ⟨D,hx,hd,hp⟩ := h _ x.property.2
    exact ⟨O ∩ D,⟨x.property.1,hx⟩,ho.isOpen.inter hd,
      h₀.unique hp ho.isOpen hd (chart_integrable ho L) p.continuous.locallyIntegrable⟩
  choose D hx hd he using hnear
  have hcov : O \ S ⊆ ⋃ i, D i := fun x h' => mem_iUnion.mpr ⟨⟨x,h'⟩,hx ⟨x,h'⟩⟩
  obtain ⟨j,hj,hc⟩ := (HereditarilyLindelofSpace.isLindelof (O \ S)).elim_countable_subcover D hd hcov
  have hm : O \ S =ᵐ[volume] O := by
    have ha : ∀ᵐ x ∂volume, x ∉ S := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hs.measure_zero volume
    filter_upwards [ha] with x h'
    exact propext (by simp [h'])
  change f =ᵐ[volume.restrict O] p.eval
  rw [← Measure.restrict_congr_set hm]
  exact ae_restrict_of_ae_restrict_of_subset hc
    ((ae_eq_restrict_biUnion_iff D hj f _).mpr (fun i _ => he i))

/-- A finite smooth partition of every compact test connects chart
identities to a distributional identity on the whole plane. -/
theorem density_of_charts (h : ∀ D, Flat D → Density L D p.eval) :
    Density L univ p.eval := by
  let U (x : P) := disk x (1/4)
  have hu (x : P) : Flat (U x) := TorusStress.flat _ (by norm_num) (by norm_num)
  intro g hg hc hs
  have hcov : tsupport g ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,(mem_disk (by norm_num : (0:ℝ) < 1/4)).mpr (by simp)⟩
  obtain ⟨s,ψ,hψ,hpart⟩ := TestLocalization.exists_finite_test_partition hg hc U
    (fun x => (hu x).isOpen) hcov
  let Q : localTests (univ : Set P) := testOfSmoothCompact hg hc hs
  let q (x : P) : localTests (univ : Set P) :=
    testOfSmoothCompact (hψ x).1 (hψ x).2.1 (subset_univ _)
  have hsum : Q = ∑ x ∈ s, q x := by
    apply Subtype.ext
    ext y
    rw [Submodule.coe_sum]
    simpa only [sum_apply,Q,q,testOfSmoothCompact_apply] using congrFun hpart y
  have hp (x : P) : L (smoothImage (per univ (q x))) =
      Moments.polynomialFunctional p univ (q x) := by
    rw [Moments.polynomial_integral]
    exact h _ (hu x) _ (hψ x).1 (hψ x).2.1 (hψ x).2.2.2
  have hq : L (smoothImage (per univ Q)) = Moments.polynomialFunctional p univ Q := by
    let T := (L.toLinearMap.comp smoothImage).comp (per univ)
    change T Q = _
    rw [hsum,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun x _ => hp x)
  rw [Moments.polynomial_integral] at hq
  exact hq

theorem global_density (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hL : ∀ f ∈ periodicVorticities hm E, L f = 0) (he : (exceptionalTorus E).Finite) :
    ∃ p : Four, Density L univ p.eval := by
  obtain ⟨p,hp⟩ := regular_density hm hc hL he
  exact ⟨p,density_of_charts (fun _ ho => remove_lifts ho (lifts_countable he) hp)⟩

end SingleControl.Counting
