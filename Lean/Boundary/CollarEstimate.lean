module

public import Boundary.LayerDrift
public import Boundary.ReversalBound
public import Boundary.ComparisonBounds

/-!
# The layer estimate during reversal

The global maximum bound controls the velocity before any restriction on
the collar width. While the collar is narrow, comparison along paths
replaces that bound by the exponentially small interior remainder. At the
terminal time the same comparison holds throughout the domain.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped Topology

theorem collar_estimate {Ω Γ : Set Plane} (dom : Domain Ω Γ) (hthin : ThinVelocity dom)
    {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) {D : ℝ → Drift Ω} {f : ℝ → Plane → ℝ}
    {m e : ℝ → ℝ → ℝ} {o : ℝ → ℝ → Scalar Ω}
    (he : ∀ δ t, e δ t = δ * (1 + m δ t) + velocitySize (curlVelocity dom (o δ t)))
    (hm : ∀ᶠ δ in 𝓝[>] 0, MemLp (m δ) 2 (volume.restrict (Icc 0 S)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), 0 ≤ m δ t)
    (hw : ReversalWindows ν S D f e)
    (hf : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, |f t y| ≤ B)
    (ho : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ O, WallPath (δ*ν) S (D δ) (o δ) O f ∧ o δ 0 = 0) :
    ∃ C₀ R c M : ℝ, ∃ β : ℝ → ℝ, 0 < R ∧ 0 < c ∧ 0 ≤ M ∧
      (∀ᶠ δ in 𝓝[>] 0, 0 ≤ β δ ∧ ∀ᵐ x ∂volume.restrict Ω, |o δ S x| ≤ β δ) ∧
      ∀ C : ℝ, C₀ ≤ C → 1 ≤ C →
        (∀ᶠ δ in 𝓝[>] 0, IntegrableOn (e δ) (Icc 0 S) ∧
          0 ≤ᵐ[volume.restrict (Icc 0 S)] e δ ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 S), accumulated (e δ) t + fourthRoot δ < R →
            e δ t ≤ C * (accumulated (e δ) t + fourthRoot δ) +
              (C * (δ * (1 + m δ t)) + M * Real.exp (-c / Real.sqrt δ))) ∧
        (∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + fourthRoot δ < R →
          0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨R,L,c,hR,hL,hc,hrev⟩ := reversal_bound dom hν hS hB hw hf ho
  obtain ⟨A,hA,hl⟩ := layer_drift (ν := ν) (S := S) dom hthin hB
  let ε (δ : ℝ) := 2 * B * Real.exp (-c / Real.sqrt δ)
  let β (δ : ℝ) := if accumulated (e δ) S + fourthRoot δ < R then ε δ else B
  have hε (δ : ℝ) : 0 ≤ ε δ := by unfold ε; positivity
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨A * (B*L),R,c,A * (2*B),β,hR,hc,by positivity,?_,?_⟩
  · filter_upwards [hrev] with δ hr
    unfold β
    split
    · next hsmall => exact ⟨hε δ,hr.2.2 hsmall⟩
    · exact ⟨hB,hr.1 S (right_mem_Icc.mpr hS.le)⟩
  intro C hC hC₁
  constructor
  · filter_upwards [hm,ho,hrev,self_mem_nhdsWithin] with δ hmδ hoδ hr hδ
    obtain ⟨O,p,_⟩ := hoδ
    have hδ₀ : 0 < δ := hδ
    have h := hl L hL hδ₀ p hr.1 hmδ.1 hmδ.2
    dsimp only at h
    rw [← funext (he δ)] at h
    refine ⟨h.1,h.2.1,?_⟩
    filter_upwards [hr.2.1,hmδ.2,ae_restrict_mem measurableSet_Icc] with t hx hn ht
    intro hsmall
    have hi : 0 ≤ accumulated (e δ) t :=
      intervalIntegral.integral_nonneg_of_ae_restrict ht.1
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) h.2.1)
    have hq : 0 ≤ accumulated (e δ) t + fourthRoot δ :=
      add_nonneg hi (Real.sqrt_nonneg _)
    refine (he δ t).trans_le ((h.2.2 t ht (ε δ) (hε δ) (hx hsmall)).trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_right hC hq)
      (add_le_add (le_mul_of_one_le_left (by positivity) hC₁) ?_)
    exact (mul_assoc A (2*B) (Real.exp (-c / Real.sqrt δ))).symm.le
  · refine Eventually.of_forall fun δ hsmall => ?_
    rw [show β δ = ε δ from ite_eq_left hsmall, mul_assoc A (2*B)]
    exact ⟨hε δ,le_mul_of_one_le_left (hε δ) hA⟩

end LocalizedBoundary
