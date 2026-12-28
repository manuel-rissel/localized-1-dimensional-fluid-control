module
public import SingleControl.JumpEnergyKinetic

/-! # Passing the sharp estimate from differentiable kinetic energies to norms -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy.Periodic
open Set Filter MeasureTheory ControlFoundations
open scoped Topology
variable {T t : ℝ} {m r q : ℝ → ℝ}

theorem differentiable_bound (ht : t ∈ Icc 0 T)
    (hm : ContinuousOn m (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hm' : ∀ s, 0 ≤ m s) (hr' : ∀ s, 0 ≤ r s)
    (hq : ContinuousOn q (Icc 0 T)) (hq' : ∀ s, 0 ≤ q s)
    (hd : ∀ s ∈ Ioo 0 T, ∃ d, HasDerivAt (fun t => q t ^ 2) d s ∧
      d ≤ 2 * (m s * q s^2 + r s * q s)) :
    q t ≤ Real.exp (∫ s in (0:ℝ)..T, m s) * (q 0 + ∫ s in (0:ℝ)..T, r s) := by
  have h (δ : ℝ) (hδ : 0 < δ) :
      Real.sqrt (q t^2+δ) ≤ Real.exp (∫ s in (0:ℝ)..T, m s) *
        (Real.sqrt (q 0^2+δ) + ∫ s in (0:ℝ)..T, r s) := by
    let f := fun s => Real.sqrt (q s^2+δ)
    have hp (s) (hs : s ∈ Ioo 0 T) :
        HasDerivAt f (deriv f s) s ∧ deriv f s ≤ m s * f s + r s := by
      obtain ⟨d,hder,hb⟩ := hd s hs
      have hd' : HasDerivAt f (d / (2 * Real.sqrt (q s^2+δ))) s :=
        (hder.add_const δ).sqrt (by positivity)
      rw [hd'.deriv,add_comm (m s * f s)]
      exact ⟨hd',divide (hm' s) (hr' s) (hq' s) hδ hb⟩
    have hc : ContinuousOn f (Icc 0 T) := ((hq.pow 2).add continuousOn_const).sqrt
    have hw := ForcedEnergyEstimate.dissipative_gronwall (E' := deriv f) (H := fun _ => 0)
      ∅ hc (Real.sqrt_nonneg _) (fun s hs _ => (hp s hs).1)
      (hm.integrableOn_compact isCompact_Icc) continuous_const.integrableOn_Icc
      (hr.integrableOn_compact isCompact_Icc) hm' (fun _ => le_rfl) hr'
      (fun _ hs _ => hm.continuousAt (Icc_mem_nhds hs.1 hs.2)) (fun _ _ _ => continuousAt_const)
      (fun _ hs _ => hr.continuousAt (Icc_mem_nhds hs.1 hs.2))
      (fun s hs _ => by rw [add_zero]; exact (hp s hs).2) ht
    simpa only [intervalIntegral.integral_zero,add_zero] using hw
  have hl (a : ℝ) : Tendsto (fun δ => Real.sqrt (q a^2+δ)) (𝓝[>] (0:ℝ)) (𝓝 (q a)) := by
    have h : Continuous (fun δ => Real.sqrt (q a^2+δ)) := by fun_prop
    simpa only [add_zero,Real.sqrt_sq (hq' a)] using
      (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto_of_tendsto (hl t) (((hl 0).add_const _).const_mul _)
    (eventually_mem_nhdsWithin.mono h)

end SingleControl.JumpEnergy.Periodic

