module

public import Boundary.DifferenceControl

/-!
# Pointwise enstrophy comparison from almost everywhere estimates

For positive time the second half of the interval has positive measure.
Select one vector for which the enstrophy comparison holds and assign it
to the exceptional times. All space-time bounds and the mixed integral
are unchanged. The resulting representative is suitable for selection
of the intermediate time in the free evolution.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Free
open Set MeasureTheory Filter Spatial

variable {Ω : Set Plane} {J : Set ℝ} {d d' : ℝ → X Ω} {Z : ℝ → ℝ}
  {τ C e L : ℝ} {v w : X Ω}

theorem Difference.mono_constant (a : Difference J C e d Z) (hCL : C ≤ L) :
    Difference J L e d Z := by
  have he := mul_le_mul_of_nonneg_right hCL a.error
  exact ⟨a.constant.trans hCL,a.error,a.velocity.mono (fun _ ht => ht.trans he),
    a.d_int,a.d_energy.trans he,a.Z_int,a.Z_energy.trans hCL,a.product_int⟩

theorem mixed_congr (Z : ℝ → ℝ) (hd : d =ᵐ[volume.restrict J] d') :
    mixed d Z =ᵐ[volume.restrict J] mixed d' Z := by
  filter_upwards [hd] with t ht
  rw [mixed,mixed,ht]

theorem Difference.congr_path (a : Difference J C e d Z)
    (hd : d =ᵐ[volume.restrict J] d') : Difference J C e d' Z := by
  have hs : (fun t => ‖d t‖^2) =ᵐ[volume.restrict J] fun t => ‖d' t‖^2 := by
    filter_upwards [hd] with t ht
    rw [ht]
  refine ⟨a.constant,a.error,?_,Integrable.congr a.d_int hs,?_,a.Z_int,a.Z_energy,
    Integrable.congr a.product_int (mixed_congr Z hd)⟩
  · filter_upwards [a.velocity,hd] with t ht h
    rwa [← h]
  · rw [← integral_congr_ae hs]
    exact a.d_energy

theorem mixed_integral_nonneg (d : ℝ → X Ω)
    (hZ : ∀ᵐ t ∂volume.restrict J, 0 ≤ Z t) : 0 ≤ ∫ t in J, mixed d Z t := by
  apply integral_nonneg_of_ae
  filter_upwards [hZ] with t ht
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht

/-- The enstrophy inequality need hold only at almost every starting time. -/
theorem Difference.from_energy (a : Difference (Ioo (τ/2) τ) C e d Z) (hτ : 0 < τ)
    (hZ : ∀ᵐ t ∂volume.restrict (Ioo (τ/2) τ), 0 ≤ Z t)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (τ/2) τ), ‖curl Ω w‖^2 ≤ ‖curl Ω (d t)‖^2 +
      L * (∫ s in Ioo (τ/2) τ, mixed d Z s)) :
    FromEnergy τ (max C L) e w := by
  classical
  let I := Ioo (τ/2) τ
  let good (u : X Ω) := ‖curl Ω w‖^2 ≤ ‖curl Ω u‖^2 +
    L * (∫ s in I, mixed d Z s)
  have ha : ∀ᵐ t ∂volume.restrict I, good (d t) := h
  have : (ae (volume.restrict I)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (show volume (Ioo (τ/2) τ) ≠ 0 by
      rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
      exact sub_pos.mpr (half_lt_self hτ))
  obtain ⟨r,hr⟩ := ha.exists
  let d' (t : ℝ) := if good (d t) then d t else d r
  have hd : d =ᵐ[volume.restrict I] d' := ha.mono (fun _ ht => (ite_eq_left ht).symm)
  have hg (t : ℝ) : good (d' t) := by
    unfold d'
    split
    · assumption
    · exact hr
  refine ⟨d',Z,(a.congr_path hd).mono_constant (le_max_left _ _),?_⟩
  intro t _
  rw [← integral_congr_ae (mixed_congr Z hd)]
  exact (hg t).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_right C L) (mixed_integral_nonneg d hZ)))

/-- Strong data permit comparison from the initial time itself. -/
theorem Difference.from_strong (a : Difference (Ioo 0 τ) C e d Z)
    (hZ : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), 0 ≤ Z t)
    (h : ‖curl Ω w‖^2 ≤ ‖curl Ω v‖^2 + L * (e + ∫ s in Ioo 0 τ, mixed d Z s)) :
    FromStrong τ (max C L) e v w := by
  refine ⟨d,Z,a.mono_constant (le_max_left _ _),?_⟩
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right C L)
    (add_nonneg a.error (mixed_integral_nonneg d hZ))))

end LocalizedBoundary.Free
