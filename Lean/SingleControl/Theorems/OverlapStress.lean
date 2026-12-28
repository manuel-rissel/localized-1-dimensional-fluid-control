module
public import SingleControl.Theorems.OverlapPairing
public import SingleControl.Theorems.CountingQuotient

/-! # Recovering every projected symmetric stress from the overlap limit -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Overlap
open Set Filter MeasureTheory FlowAnalysis LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Counting
open Planar.Interior.Shifts (disk)
open TwoDisk (Supported Steady relocate)
open Planar.Overlap (vortex Entry)
open PhysicalStress (stressDivergence)
open GlobalVectorCalculus (planarCurl)
open scoped ContDiff Topology InnerProductSpace

variable {O : Set Plane} {s r ρ : ℝ} {p z : Plane} {M : Submodule ℝ (Scalar O)}
  {A : Submodule ℝ (Plane → Plane)}

theorem represent (ho : IsOpen O) (L : Scalar O →L[ℝ] ℝ) :
    ∃ H : Plane → ℝ, LocallyIntegrable H volume ∧
      ∀ (q : Scalar O) (f : Plane → ℝ), ⇑q =ᵐ[volume.restrict O] f →
        L q = ∫ x, H x * f x := by
  let u := (InnerProductSpace.toDual ℝ (Scalar O)).symm L
  have hi := (memLp_indicator_iff_restrict ho.measurableSet).mpr (Lp.memLp u)
  refine ⟨O.indicator ⇑u,hi.locallyIntegrable (by norm_num),?_⟩
  intro q f he
  have h : ⟪u,q⟫_ℝ = L q := InnerProductSpace.toDual_symm_apply
  rw [← h,L2.inner_def]
  simp_rw [← Set.indicator_mul_left O (⇑u) f]
  rw [integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  change ⟪u x,q x⟫_ℝ = _
  rw [Real.inner_apply,hx,mul_comm]

theorem compact_stress {S : Entry → Plane → ℝ} (hc : ∀ j, HasCompactSupport (S j)) :
    HasCompactSupport (planarCurl (stressDivergence S)) := by
  have h₁ : HasCompactSupport (fun x => (stressDivergence S x).1) :=
    ((hc .nn).fderiv_apply ℝ (1,0)).add ((hc .ne).fderiv_apply ℝ (0,1))
  have h₂ : HasCompactSupport (fun x => (stressDivergence S x).2) :=
    ((hc .ne).fderiv_apply ℝ (1,0)).add ((hc .ee).fderiv_apply ℝ (0,1))
  exact (h₂.fderiv_apply ℝ (1,0)).sub (h₁.fderiv_apply ℝ (0,1))

/-- The scalar space is the inverse image of the velocity space by
Biot–Savart. For every compact symmetric stress in the smaller disk the
curl of its divergence belongs to that inverse image. -/
theorem stress (ho : IsOpen O) (hM : IsClosed (M : Set (Scalar O)))
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      Member M (TwoDisk.mixed u v))
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ A)
    (S : Entry → Plane → ℝ) (hS : ∀ j, ContDiff ℝ ∞ (S j))
    (hc : ∀ j, HasCompactSupport (S j)) (he : ∀ j, tsupport (S j) ⊆ disk z (ρ-r)) :
    Member M (planarCurl (stressDivergence S)) := by
  have hm : MemLp (planarCurl (stressDivergence S)) 2 (volume.restrict O) :=
    (GlobalVectorCalculus.planarCurl_contDiff
      (PhysicalStress.stressDivergence_contDiff hS)).continuous.memLp_of_hasCompactSupport
        (compact_stress hc)
  refine ⟨_,?_,hm.coeFn_toLp⟩
  apply (Separation.mem_iff_all_annihilators_vanish M hM _).mpr
  intro L hL
  obtain ⟨H,hi,h⟩ := represent ho L
  rw [h _ _ hm.coeFn_toLp]
  refine symmetric hi ?_ hs hsr hr hz ht S hS hc he
  intro u v hu hv hs₁ h₁ h₂
  obtain ⟨q,hq,hq'⟩ := hint _ _ hu hv hs₁ h₁ h₂
  exact (h _ _ hq').symm.trans (hL q hq)

end SingleControl.Theorems.Overlap
