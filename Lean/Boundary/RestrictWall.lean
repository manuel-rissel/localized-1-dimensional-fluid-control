module

public import Boundary.WallPath
import Boundary.TimeRestart

/-!
# Restriction of the scalar evolution to a time window

Translate the left endpoint to zero. Subtracting the two weak identities
removes the earlier flux and retains the continuous value at the new origin.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped InnerProductSpace

theorem shift_preserving {a b : ℝ} : MeasurePreserving (fun t : ℝ => a+t)
    (volume.restrict (Icc 0 (b-a))) (volume.restrict (Icc a b)) :=
  EnergyVelocity.restart_measure a b

theorem WallPath.translate {Ω : Set Plane} {S κ : ℝ}
    {D : ℝ → Scalar Ω →L[ℝ] H Ω} {u : ℝ → Scalar Ω} {W : ℝ → H Ω}
    {f : ℝ → Plane → ℝ} (p : WallPath κ S D u W f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
    WallPath κ (b-a) (fun t => D (a+t)) (fun t => u (a+t))
      (fun t => W (a+t)) (fun t => f (a+t)) := by
  have hs : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha hb
  have hm : MapsTo (fun t => a+t) (Icc 0 (b-a)) (Icc 0 S) := by
    rintro t ⟨h₁,h₂⟩
    exact hs ⟨le_add_of_nonneg_right h₁,by linarith⟩
  have hμ := shift_preserving (a := a) (b := b)
  have hle := Measure.restrict_mono_set volume hs
  refine ⟨p.continuous.comp (continuous_const.add continuous_id).continuousOn hm,
    hμ.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hs p.gradient),
    (p.dissipation.mono_measure hle).comp_measurePreserving hμ,
    hμ.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hs p.drift),
    (p.bound.mono_measure hle).comp_measurePreserving hμ,?_⟩
  intro q t ht
  let A := fun s => D s (u s) - κ • W s
  have hi {s : ℝ} (h : s ∈ Icc 0 S) : IntervalIntegrable A volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
      (IntegrableOn.mono_set (p.flux.integrable (by norm_num)) (Icc_subset_Icc_right h.2))
  have h₀ : a ∈ Icc 0 S := ⟨ha,hab.trans hb⟩
  change ⟪q.val,u (a+t) - u (a+0)⟫_ℝ = ⟪testGrad Ω q,∫ s in (0:ℝ)..t, A (a+s)⟫_ℝ
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    ← sub_sub_sub_cancel_right (u (a+t)) (u a) (u 0),inner_sub_right,
    p.equation q _ (hm ht),p.equation q _ h₀,← inner_sub_right,
    intervalIntegral.integral_interval_sub_left (hi (hm ht)) (hi h₀)]

end LocalizedBoundary
