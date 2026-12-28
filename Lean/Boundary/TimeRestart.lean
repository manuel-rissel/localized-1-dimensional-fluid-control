module
public import Boundary.EnergyFlow
public import Boundary.IntervalForce

/-!
# Restriction and restart of an energy velocity

Translation by the start time identifies the two time measures. Subtracting
the variational identities at the start and end of a subinterval keeps the
given force, translated by the same amount as the velocity.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}

theorem restrict_time (a : EnergyVelocity Ω ν T x F) {d : ℝ} (hd : d ≤ T) :
    ∃ b : EnergyVelocity Ω ν d x F, b.U = a.U ∧ b.w = a.w := by
  have hs : Icc (0:ℝ) d ⊆ Icc 0 T := Icc_subset_Icc_right hd
  refine ⟨{
    U := a.U
    w := a.w
    continuous := a.continuous.mono hs
    initial := a.initial
    tangent := fun t ht => a.tangent t (hs ht)
    energy := a.energy.mono_measure (Measure.restrict_mono_set _ hs)
    agrees := ae_restrict_of_ae_restrict_of_subset hs a.agrees
    equation := fun l t ht => a.equation l t (hs ht) }, rfl, rfl⟩

theorem restart_measure (s T : ℝ) :
    MeasurePreserving (fun t => s + t)
      (volume.restrict (Icc 0 (T-s))) (volume.restrict (Icc s T)) := by
  have he : (fun t => s + t) ⁻¹' Icc s T = Icc 0 (T-s) := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_add_left volume s).restrict_preimage measurableSet_Icc

private theorem eval_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 (volume.restrict (Icc 0 T))) (v : E) :
    IntegrableOn (fun t => D t v) (Icc 0 T) :=
  (hd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)).integrable (by norm_num)

/-- The initial condition at the new origin is the value of the continuous
representative. No choice of an almost-everywhere velocity value is needed. -/
theorem restart (a : EnergyVelocity Ω ν T x F) (_h : Domain Ω Γ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∃ b : EnergyVelocity Ω ν (T-s) (a.U s) (fun t => F (s+t)),
      b.U = (fun t => a.U (s+t)) ∧ b.w = (fun t => a.w (s+t)) := by
  have hm : MapsTo (fun t => s+t) (Icc 0 (T-s)) (Icc 0 T) := by
    rintro t ⟨h₁, h₂⟩
    exact ⟨add_nonneg hs.1 h₁, by linarith⟩
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have hμ := restart_measure s T
  refine ⟨{
    U := fun t => a.U (s+t)
    w := fun t => a.w (s+t)
    continuous := a.continuous.comp (continuous_const.add continuous_id).continuousOn hm
    initial := by rw [add_zero]
    tangent := fun _ ht => a.tangent _ (hm ht)
    energy := (a.energy.mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving hμ
    agrees := hμ.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset hsub a.agrees)
    equation := ?_ }, rfl, rfl⟩
  intro K l t ht v
  let p := fun r => velocityRHS l ν F a.w r v
  have hp : IntegrableOn p (Icc 0 T) := eval_integrable (E := X Ω) (a.dual l hf) v
  have hi : IntervalIntegrable p volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hp.mono_set (Icc_subset_Icc_right hs.2))
  have hj : IntervalIntegrable p volume s (s+t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right ht.1)).mpr
      (hp.mono_set (Icc_subset_Icc hs.1 (hm ht).2))
  change ⟪val Ω v, a.U (s+t)⟫_ℝ = ⟪val Ω v, a.U s⟫_ℝ + ∫ r in (0:ℝ)..t, p (s+r)
  rw [a.equation l _ (hm ht), a.equation l _ hs, intervalIntegral.integral_comp_add_left,
    add_zero, add_assoc, intervalIntegral.integral_add_adjacent_intervals hi hj]

end LocalizedBoundary.EnergyVelocity
