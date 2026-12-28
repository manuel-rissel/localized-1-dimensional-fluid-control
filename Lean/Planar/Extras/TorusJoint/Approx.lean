module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceShift
public import ControlFoundations.ForceCauchy
public import ControlFoundations.EnergyApproximation

/-!
# A common approximation of the physical force for all starting times

Approximate directly at Sobolev order `m - 1`. The smooth drives vanish
outside the original time interval. Their normalized differences therefore
have the same integral over the doubled horizon, which accommodates
every translation by a starting time in `[0,T]`.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusJoint

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev ControlFoundations
open ControlFoundations.Registry PhysicalForcedReference
open ControlFoundations.PhysicalObservations (physical)
open ControlFoundations.ForcedEvolution (ForceCauchy)
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

private theorem same_integral {X Y : Type*} [Zero X] [NormedAddCommGroup Y] {T : ℝ}
    (hT : 0 < T) (G : X → Y) {a b : ℝ → X} (ha : tsupport a ⊆ Ioo 0 T)
    (hb : tsupport b ⊆ Ioo 0 T) :
    (∫ t in Icc 0 (T + T), ‖G (a t) - G (b t)‖ ^ 2) =
      ∫ t in Icc 0 T, ‖G (a t) - G (b t)‖ ^ 2 := by
  have hz : ∀ t ∉ Icc 0 T, ‖G (a t) - G (b t)‖ ^ 2 = 0 := by
    intro t ht
    have h₁ : t ∉ tsupport a := fun h => ht (Ioo_subset_Icc_self (ha h))
    have h₂ : t ∉ tsupport b := fun h => ht (Ioo_subset_Icc_self (hb h))
    simp [image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂]
  have hsub : Icc 0 T ⊆ Icc 0 (T + T) := Icc_subset_Icc_right (le_add_of_nonneg_right hT.le)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t (fun h => ht (hsub h))

/-- One sequence controls the normalized equations on the doubled
horizon and recovers the physical force on each translated subinterval. -/
theorem force_data {m : ℕ} {T : ℝ} {f : ℝ → L2} (hT : 0 < T) (hf : MemL2Hs (m-1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ F : ℕ → Family, ForceCauchy m (T+T) F ∧
      ∀ s d : ℝ, 0 ≤ s → 0 ≤ d → s+d ≤ T →
        Tendsto (fun n => ∫ t in Icc 0 d,
          ‖physical (field (ForceCost.shift s (F n)) t) - f (s+t)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, _, ha, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F _ hs _ he h₁ h₂ using fun n => ForceDensity.approximate hf hr (a n) (ha n)
  have hscaled : Tendsto (fun n => period ^ 2 * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (period ^ 2)
  have hnorm : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (physical (field (F n) t) - f t) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (h₁ n).le) hscaled
  have hphys : Tendsto (fun n => ∫ t in Icc 0 T,
      ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (h₂ n).le) hlim
  refine ⟨F, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := (ForceDensity.normalized_bounds hf F hnorm).1 ε hε
    refine ⟨N, fun n hn k hk => ?_⟩
    exact lt_of_eq_of_lt (same_integral hT (realize (m-1)) (hs n) (hs k)) (hN n hn k hk)
  · intro s d hs₀ hd hend
    have hi (n : ℕ) : IntegrableOn
        (fun t => ‖physical (field (F n) t) - f t‖ ^ 2) (Icc 0 T) := by
      have hm := EnergyApproximation.memLp_data (he n)
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact ForceCost.shift_tendsto hi (fun _ _ => sq_nonneg _) hphys hs₀ hd hend

end Planar.Extras.TorusJoint
