module

public import SingleControl.PulsePassage
public import Boundary.TimeRestart
import Mathlib.Tactic.Linarith

/-!
# Power identity on an interval with one-sided endpoints

The values at the two ends are supplied by the integrated equation.
In particular the right endpoint can be the value just before a jump.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 900000

variable {Ω Γ : Set Plane} {T a b : ℝ} {u : ℝ → X Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {x y : H Ω}

private theorem shift_mem {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ → W →L[ℝ] ℝ}
    (h : MemLp F 2 (time T)) (hsub : Icc a b ⊆ Icc 0 T) :
    MemLp (F ∘ (fun t => a+t)) 2 (time (b-a)) :=
  (h.mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving
    (EnergyVelocity.restart_measure a b)

private theorem end_power (dom : Domain Ω Γ)
    (hu : MemLp u 2 (time T)) (hd : MemLp D 2 (time T))
    (hx : x ∈ Solenoidal Ω) (hy : y ∈ Solenoidal Ω) (hT : 0 ≤ T)
    (hm : ∀ z : X Ω, ∀ᵐ t ∂time T, ⟪val Ω z,val Ω (u t)⟫_ℝ =
      ⟪val Ω z,x⟫_ℝ + ∫ r in (0:ℝ)..t, D r z)
    (he : ∀ z : X Ω, ⟪val Ω z,y⟫_ℝ = ⟪val Ω z,x⟫_ℝ + ∫ r in (0:ℝ)..T, D r z) :
    ‖y‖^2 = ‖x‖^2 + 2 * ∫ r in (0:ℝ)..T, D r (u r) := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hm' (i : m.ι) : ∀ᵐ t ∂time T,
      ⟪(m.velocity i).val,val Ω (u t)⟫_ℝ = dom.coeff m x D i t := by
    filter_upwards [hm (dom.modeJet m i)] with t ht
    rw [Domain.coeff,← dom.modeJet_val]
    exact ht
  have hz := dom.coefficient_energy m x hx u D hd hu hm' T ⟨hT,le_rfl⟩
  have hterminal (i : m.ι) : dom.coeff m x D i T = ⟪(m.velocity i).val,y⟫_ℝ := by
    rw [Domain.coeff,← dom.modeJet_val,he]
  simp_rw [hterminal] at hz
  exact tendsto_nhds_unique (dom.initial_squares m hy) hz

private theorem shifted_power (P : ℝ → ℝ) (a t : ℝ) :
    (∫ r in (0:ℝ)..t, P (a+r)) = (∫ r in a..a+t, P r) := by
  rw [intervalIntegral.integral_comp_add_left P a,add_zero]

theorem segment_power (dom : Domain Ω Γ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hu : MemLp u 2 (time T)) (hd : MemLp D 2 (time T))
    (hx : x ∈ Solenoidal Ω) (hy : y ∈ Solenoidal Ω)
    (hm : ∀ z : X Ω, ∀ᵐ t ∂volume.restrict (Ioo a b), ⟪val Ω z,val Ω (u t)⟫_ℝ =
      ⟪val Ω z,x⟫_ℝ + ∫ r in a..t, D r z)
    (he : ∀ z : X Ω, ⟪val Ω z,y⟫_ℝ = ⟪val Ω z,x⟫_ℝ + ∫ r in a..b, D r z) :
    ‖y‖^2 = ‖x‖^2 + 2 * ∫ r in a..b, D r (u r) := by
  let f (t : ℝ) := a+t
  have hsub := Icc_subset_Icc ha hb
  have hμ := EnergyVelocity.restart_measure a b
  have hw : MemLp (u ∘ f) 2 (time (b-a)) :=
    (hu.mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving hμ
  have hD : MemLp (D ∘ f) 2 (time (b-a)) :=
    shift_mem (W := X Ω) hd hsub
  have hm' (z : X Ω) : ∀ᵐ t ∂time (b-a), ⟪val Ω z,val Ω ((u ∘ f) t)⟫_ℝ =
      ⟪val Ω z,x⟫_ℝ + ∫ r in (0:ℝ)..t, (D ∘ f) r z := by
    have hi : ∀ᵐ t ∂volume.restrict (Icc a b), ⟪val Ω z,val Ω (u t)⟫_ℝ =
        ⟪val Ω z,x⟫_ℝ + ∫ r in a..t, D r z := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact hm _
    filter_upwards [hμ.quasiMeasurePreserving.ae hi] with t ht
    exact ht.trans (congrArg (_ + ·) (shifted_power (fun r => D r z) a t).symm)
  have he' (z : X Ω) : ⟪val Ω z,y⟫_ℝ = ⟪val Ω z,x⟫_ℝ + ∫ r in (0:ℝ)..b-a, (D ∘ f) r z := by
    have hz := shifted_power (fun r => D r z) a (b-a)
    rw [add_sub_cancel] at hz
    exact (he z).trans (congrArg (_ + ·) hz.symm)
  have hfinal := end_power dom hw hD hx hy (sub_nonneg.mpr hab) hm' he'
  let P (r : ℝ) := D r (u r)
  change ‖y‖^2 = ‖x‖^2 + 2*(∫ r in (0:ℝ)..b-a, P (a+r)) at hfinal
  rw [intervalIntegral.integral_comp_add_left P a,add_zero,add_sub_cancel] at hfinal
  exact hfinal

end SingleControl.Pulse.Cartesian
