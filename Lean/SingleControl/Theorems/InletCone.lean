module
public import SingleControl.Theorems.CellEffective

/-! # The inlet cone in terms of the positive height on the inlet

The normal flux is negative wherever the vorticity trace is nonzero.
No inverse for the height coordinate and no branch choice are required.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory Cone AppendixWall

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {Q φ f : X → ℝ} {R : ℝ}

theorem inlet_cone (hφ : Measurable φ) (hφ₂ : MemLp φ 2 μ) (hq : Measurable Q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |Q x| ≤ R)
    (hin : ∀ᵐ x ∂μ, φ x ≠ 0 → Q x = -f x ∧ 0 < f x)
    (u : Lp ℝ 2 μ) :
    u ∈ closure (ClosedCone.sums (shapeDirections μ Q φ)) ↔
      ∃ H : ℝ → ℝ, Measurable H ∧ (∀ r, 0 ≤ H r) ∧
        ⇑u =ᵐ[μ] fun x => φ x * H (f x) := by
  rw [shape_exactcone hφ hφ₂ hq hR hb]
  constructor
  · rintro ⟨H,hs,he⟩
    let G := fun r : ℝ => max (H (-r)) 0
    have hg : Measurable G :=
      ((Lp.stronglyMeasurable H).measurable.comp measurable_id.neg).max measurable_const
    refine ⟨G,hg,fun _ => le_max_right _ _,?_⟩
    have ht := (ae_withDensity_iff (hφ.enorm.pow_const 2)).mp
      (ae_of_ae_map hq.aemeasurable hs)
    filter_upwards [he,ht,hin] with x hx hs hi
    rw [hx]
    by_cases hz : φ x = 0
    · simp [hz]
    obtain ⟨heq,hpos⟩ := hi hz
    have hp := (hs (pow_ne_zero 2 (enorm_ne_zero.mpr hz))).1
    have hneg : Q x < 0 := heq.trans_lt (neg_neg_of_pos hpos)
    have hH : 0 ≤ H (Q x) := by
      by_contra! h
      exact hp.not_gt (mul_pos_of_neg_of_neg hneg h)
    simp only [G,← heq,max_eq_left hH]
  · rintro ⟨H,hH,hpos,he⟩
    let G := (Iio (0:ℝ)).indicator (fun r => H (-r))
    have hg : Measurable G :=
      (hH.comp measurable_id.neg).indicator measurableSet_Iio
    have hG : ⇑u =ᵐ[μ] fun x => φ x * G (Q x) := by
      filter_upwards [he,hin] with x hx hi
      rw [hx]
      by_cases hz : φ x = 0
      · simp [hz]
      obtain ⟨heq,hp⟩ := hi hz
      rw [show G (Q x) = _ from indicator_of_mem
        (show Q x ∈ Iio 0 from heq.trans_lt (neg_neg_of_pos hp)) (fun r => H (-r)),heq,neg_neg]
    have hm := (memLp_weighted hφ hq hg).mp ((Lp.memLp u).ae_eq hG)
    refine ⟨hm.toLp G,?_,hG.trans (weighted_congr hφ hq hm.coeFn_toLp.symm)⟩
    filter_upwards [hm.coeFn_toLp] with r hr
    rw [hr]
    by_cases hn : r < 0
    · rw [show G r = _ from indicator_of_mem (show r ∈ Iio 0 from hn) (fun t => H (-t))]
      exact ⟨mul_nonpos_of_nonpos_of_nonneg hn.le (hpos _),fun e => (hn.ne e).elim⟩
    · simp [G,hn]

end SingleControl.Theorems
