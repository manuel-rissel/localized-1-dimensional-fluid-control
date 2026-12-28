module

public import Boundary.Contact
public import Boundary.PathComparison

/-!
# Decay of the reversal in the interior

The maximum principle controls the entire solution by the size of its
boundary values. Away from the wall, comparison along each admissible
path gives exponential decay. At the terminal time the path hypothesis
covers the whole domain up to a null set.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped Topology

theorem reversal_bound {Ω Γ : Set Plane} (dom : Domain Ω Γ) {ν S B : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hB : 0 ≤ B)
    {D : ℝ → Drift Ω} {f : ℝ → Plane → ℝ} {e : ℝ → ℝ → ℝ} {o : ℝ → ℝ → Scalar Ω}
    (hw : ReversalWindows ν S D f e)
    (hf : ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, |f t y| ≤ B)
    (ho : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ O, WallPath (δ*ν) S (D δ) (o δ) O f ∧ o δ 0 = 0) :
    ∃ R L c : ℝ, 0 < R ∧ 0 ≤ L ∧ 0 < c ∧ ∀ᶠ δ in 𝓝[>] 0,
      (∀ t ∈ Icc 0 S, ∀ᵐ x ∂volume.restrict Ω, |o δ t x| ≤ B) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S),
        accumulated (e δ) t + fourthRoot δ < R → ∀ᵐ x ∂volume.restrict Ω,
        L * (accumulated (e δ) t + fourthRoot δ) < Metric.infDist x (frontier Ω) →
        |o δ t x| ≤ 2*B*Real.exp (-c/Real.sqrt δ)) ∧
      (accumulated (e δ) S + fourthRoot δ < R → ∀ᵐ x ∂volume.restrict Ω,
        |o δ S x| ≤ 2*B*Real.exp (-c/Real.sqrt δ)) := by
  obtain ⟨R,L,c,hR,hL,hc,hw⟩ := hw
  refine ⟨R,L,c,hR,hL,hc,?_⟩
  filter_upwards [hw,ho,self_mem_nhdsWithin] with δ hwin hp hδ
  obtain ⟨O,p,hi⟩ := hp
  have hk := mul_pos (show 0 < δ from hδ) hν
  have h₀ : ∀ᵐ x ∂volume.restrict Ω, |o δ 0 x| ≤ B := by
    rw [hi]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    simpa only [hx,Pi.zero_apply,abs_zero] using hB
  have hcmp (t : ℝ) (ht : t ∈ Icc 0 S) :
      ∀ᵐ x ∂volume.restrict Ω,
        PathWindow (D δ) (δ*ν) t 0 f x 0 0 (c / Real.sqrt δ) →
        |o δ t x| ≤ 2*B*Real.exp (-c/Real.sqrt δ) := by
    filter_upwards [p.compare dom hk hB h₀ hf ht] with x hx
    intro h
    rw [← hi] at h
    simpa only [sub_zero,zero_add,neg_div] using
      hx 0 0 _ (abs_zero.trans_le hB) le_rfl h
  refine ⟨fun t ht => p.bound_abs dom hk.le h₀ ((ae_restrict_mem measurableSet_Icc).mono hf) ht,
    ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hwin.1] with t ht h
    intro hsmall
    filter_upwards [hcmp t ht,h hsmall] with x hx hw' using fun hfar => hx (hw' hfar)
  · intro hsmall
    filter_upwards [hcmp S (right_mem_Icc.mpr hS.le),hwin.2 hsmall] with x hx hw' using hx hw'

end LocalizedBoundary
