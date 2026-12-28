module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Reduction
public import ScalarForcing.Recovery
public import ScalarForcing.OrbitPull

/-!
# One fixed smooth localized actuator on the two-dimensional torus

The sole actuating field is W = A + F. Its availability is by a direct
pulse. The speeded Euler orbit, including its reversed affine evolution,
generates differences of rotated copies. Local interactions and the
nonzero mixed torque then yield local sources. This discharges LocalRecovery
for every compact parameter space, with the given body force present.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients PhysicalObservations ForcedEvolution ForcedSpace
open Registry Families ForcedGeometry PhysicalTranslation

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

/-- Local availability for the actual scalar actuator. -/
theorem local_recovery : LocalRecovery := by
  intro K _ _ _ m hm ν T hν hT f hf he z a ha hs
  have hsmall : a < 1/10 := by linarith
  let g := repeated z ha
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  let D := ConstructedSmoothEvolution.freeData _ hν'
  let Q := ForceCost.Q m f (ForcedStability.forceCost m (ν/period^2))
  let e := ForcedReach.evolution K (fun _ => field z ha) m ν T f he
  have hg : ∀ i, g i ∈ solenoidalFields := repeated_solenoidal z ha
  have H : Model e hν' D Q := FullControl.model K hm hν hT hf he g hg D
  have hW : realize m (g 0) ∈ ambient e H.idle := by
    have hmean : PhysicalMean.physicalMean (g 0 : Registry.Plane → Registry.Plane) = 0 :=
      Localized.pair_span_mean z ha _ ((physicalSpan (Localized.pair z ha)).add_mem
        (Submodule.subset_span (mem_range_self 0)) (Submodule.subset_span (mem_range_self 1)))
    let d : strong m := ⟨realize m (g 0),(mem_strong_iff _ _).mpr
      ⟨g 0,hg 0,hmean,rfl⟩⟩
    apply (mem_ambient_iff _ H.idle d).mpr
    exact ForcedPulse.available_span hm hν hf he g hg d
      (realize_mem m g _ (Submodule.subset_span (mem_range_self 0)))
  have h0 : realize m (rotW ha 0) ∈ pull z (ambient e H.idle) := by
    rw [mem_pull,rotW_zero,map_add (translate z)]
    exact hW
  have hlocal := recover_local ((FullControl.rules e hν' hm D Q H).pullback z)
    ((mixedClosure e hν' hm D Q H).pullback z) ha hsmall h0
    (inserts_pull_full hν' hm H z ha hsmall)
  let O := LocalTorusForcing.toTorus '' Disk.region a
  have ho : IsOpen O :=
    PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ (Disk.isOpen_region a)
  have hn : O.Nonempty := ⟨_,_,Disk.zero_mem ha,rfl⟩
  let p := CircularReduction.center a 0
  let V := (fun x => x - LocalTorusForcing.toTorus p) ⁻¹' O
  have hV : IsOpen V := ho.preimage (continuous_id.sub continuous_const)
  obtain ⟨q,hq⟩ := hn
  have hq' : q + LocalTorusForcing.toTorus p ∈ V := by
    simpa only [V,mem_preimage,add_sub_cancel_right] using hq
  exact ⟨(fun x => x - LocalTorusForcing.toTorus z) ⁻¹' V,
    hV.preimage (continuous_id.sub continuous_const),
    ⟨q + LocalTorusForcing.toTorus p + LocalTorusForcing.toTorus z,
      by simpa only [mem_preimage,add_sub_cancel_right] using hq'⟩,
    translated_local z (translated_local p hlocal)⟩

/-- The open set is fixed before the viscosity, time,
data, tolerance, observation space and length of the final window. -/
theorem one_profile {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    Statement ω :=
  one_profile_of_local_recovery local_recovery hω hne

/-- Expanded statement with one real input and a one-dimensional
space of admissible spatial profiles. -/
theorem rank_one {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Registry.Plane), IsProfile ω W ∧
      Module.finrank ℝ (Submodule.span ℝ ({toL2 W} : Set L2)) = 1 ∧
      ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
      ∀ f : ℝ → L2, PrescribedForce r T f →
      ∀ x y : L2, Velocity x → Velocity y → MemHs r y →
      mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
      ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
      ∀ δ : ℝ, 0 < δ → δ < T →
      ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
        tsupport α ⊆ Ioo (T-δ) T ∧
        ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
          Terminal r ε E (u T) y := by
  obtain ⟨W,hW,hc⟩ := one_profile hω hne
  exact ⟨W,hW,finrank_span_singleton hW.2.2.2.2.2.1,hc⟩

end ControlFoundations.ScalarForcing
