module
public import Boundary.EnergyVelocity
public import Boundary.MomentumSpatial
public import Boundary.AllTests

/-!
# The momentum equation on a free interval

For each spatial test, the pairing with the continuous velocity is a
primitive of the variational right-hand side. Testing that primitive
in time gives the distributional equation. The energy representative
and the continuous velocity need agree only almost everywhere.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}
  (a : EnergyVelocity Ω ν T x F)
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

omit spatialPair in
theorem energy_H1 :
    MemLp (fun t => (⟨(a.w t).val,(a.w t).property.1⟩ : H1 Ω))
      2 (volume.restrict (Ioo (0:ℝ) T)) := by
  let j : X Ω →L[ℝ] H1 Ω := (X Ω).subtypeL.codRestrict (H1 Ω) (fun v => v.property.1)
  exact (j.comp_memLp' a.energy).mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)

theorem normal_zero (c : Chart Ω Γ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    NormalTrace c 0 0 (a.U t) := (normalTrace_zero_iff c _).mpr (a.tangent t ht)

omit spatialPair in
/-- The energy velocity satisfies the pressure-free momentum equation
with the given force and zero controls. -/
theorem momentum (h : Domain Ω Γ) (hf : MemLp F 2 τ) :
    Momentum ν T a.U (fun t => ⟨(a.w t).val,(a.w t).property.1⟩) F := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  intro φ hφ hk hs hd χ hχ _ hχs
  have hp := Free.residual_pairable (ν := ν) a.continuous a.energy_H1 hf hφ hk hχ
  refine ⟨Eventually.of_forall hp.1,hp.2.mono_set Ioo_subset_Icc_self,?_⟩
  obtain ⟨v,hv⟩ := momentum_spatial h.isOpen hφ hk hs hd l
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have he := h.weak_all_tests m x a.U (velocityRHS l ν F a.w) (a.dual l hf)
    (fun t ht i => by simpa only [h.modeJet_val] using a.equation l t ht (h.modeJet m i))
    v χ hχ hχs
  conv_rhs => rw [← neg_zero,← he,← integral_neg]
  apply integral_congr_ae
  have ha := a.agrees.filter_mono (ae_mono (Measure.restrict_mono_set _ Ioo_subset_Icc_self))
  filter_upwards [ha] with t ht
  rw [ht,(hv (a.w t) (F t) ν χ t).2,velocityRHS_apply]

end LocalizedBoundary.EnergyVelocity
