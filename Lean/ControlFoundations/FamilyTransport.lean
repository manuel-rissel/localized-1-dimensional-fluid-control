module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FamilyHorizon
public import ControlFoundations.UniformTransport
public import ControlFoundations.TransportTrajectory
public import ControlFoundations.SmoothFamilyLocal

/-!
# Transport of a continuously varying amplitude

An auxiliary reference uses two spatial directions, both of which may
already be limits. First fix the length of its return. Only then replace
the auxiliary force on that fixed interval. The perturbation of the
incoming family is controlled in Hᵐ alone.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic PhysicalForcedReference
open TransportAvailability TwoPulse ReturnClock
open PhysicalObservations (strong mem_strong_iff)

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {ν T : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

/-- Approximation of the specified *nonlinear* reference on a fixed interval. -/
def Replaces (K : Type*) [TopologicalSpace K] [CompactSpace K] (hν : 0 < ν)
    (m : ℕ) (g : Fin 2 → SmoothField) : Prop :=
  ∀ {D : ℝ} (hD : 0 < D) (v : K → Reference ν D),
    Continuous (fun p => realize m ((v p).state 0)) →
    Continuous (fun z : K × Icc (0 : ℝ) D => realize m (field (v z.1).force z.2)) →
    Continuous (fun p => realize m ((v p).state D)) →
    ∀ hid : ∀ U, (evolution K hν m g D).Relates U U,
    (∀ t ∈ Icc (0 : ℝ) D, ∀ p, projection (m : ℝ) (realize m (field (v p).force t)) ∈
        ambient (evolution K hν m g D) hid) →
    ∀ ε > 0, ∃ U : C(K,smoothStates m),
      (∀ p, Reach m ν g D (FamilyPhysical.state m ((v p).state 0)
        ((v p).divergence 0 ⟨le_rfl,hD.le⟩)) (U p)) ∧
      ∀ p, ‖(U p).val - realize m ((v p).state D)‖ < ε

omit [CompactSpace K] in
theorem force_continuous (Y Z : SmoothField) (m : ℕ) (amp : C(K,ℝ)) (δ : ℝ) :
    Continuous (fun z : K × Icc (0 : ℝ) δ =>
      realize m (field (TwoPulse.family Y Z (amp z.1) δ) z.2)) := by
  have ht : Continuous (fun z : K × Icc (0 : ℝ) δ => (z.2 : ℝ) / δ) :=
    (continuous_subtype_val.comp continuous_snd).div_const δ
  have hd := (contDiff_infty_iff_deriv.mp returnPulse_contDiff).2.continuous
  change Continuous (fun z : K × Icc (0 : ℝ) δ => realize m
    (TwoPulse.force Y Z (amp z.1) δ z.2))
  simp only [TwoPulse.force,map_add,map_smul]
  exact (continuous_const.smul ((hd.comp ht).smul continuous_const)).add
    (continuous_const.smul (((amp.continuous.comp continuous_fst).mul
      (injectionPulse_contDiff.continuous.comp ht)).smul continuous_const))

set_option maxHeartbeats 1200000 in
theorem transport_mem (hν : 0 < ν) (hm : 4 ≤ m) (hT : 0 < T)
    (hid : ∀ U, (evolution K hν m g T).Relates U U)
    (hr : Replaces K hν m g)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hAY : realize m Y ∈ ambient (evolution K hν m g T) hid)
    (hAZ : realize m (W 0) ∈ ambient (evolution K hν m g T) hid)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (hz : PhysicalMean.physicalMean (W 1) = 0) :
    realize m (W 1) ∈ ambient (evolution K hν m g T) hid := by
  let d : strong m := ⟨realize m (W 1),(mem_strong_iff m _).mpr
    ⟨W 1,hWd 1 (by norm_num),hz,rfl⟩⟩
  apply (mem_ambient_iff _ hid d).mpr
  intro U amp ε hε
  choose v hv hvU using fun p => (mem_smoothStates_iff m _).mp (U p).property
  have hvc : Continuous (fun p => realize m (v p)) :=
    (continuous_subtype_val.comp U.continuous).congr (fun p => (hvU p).symm)
  have he := half_pos hε
  obtain ⟨ρ,hρ,hnear⟩ := UniformTransport.endpoint_near hν m hm Y W hY hstat hkernel
    hWd hW v hv amp hvc amp.continuous he
  refine ⟨ρ,hρ,?_⟩
  intro a b _ _ hab hlen U' hU'
  let δ := b-a
  have hδ : 0 < δ := sub_pos.mpr hab
  choose u hu huU using fun p => (mem_smoothStates_iff m _).mp (U' p).property
  have huc : Continuous (fun p => realize m (u p)) :=
    (continuous_subtype_val.comp U'.continuous).congr (fun p => (huU p).symm)
  let R := fun p => reference hν Y (W 0) (u p) (hu p) (amp p) δ
  have hstart (p : K) : realize m ((R p).state 0) = (U' p).val := by
    rw [show (R p).state 0 = u p from reference_initial _ _ _ _ _ _ _,huU]
  have h₀ : Continuous (fun p => realize m ((R p).state 0)) :=
    (continuous_subtype_val.comp U'.continuous).congr (fun p => (hstart p).symm)
  have h₁ : Continuous (fun p => realize m ((R p).state δ)) :=
    UniformTransport.continuous_endpoint hν hδ m hm Y (W 0) u hu amp huc amp.continuous
  have hid' := idle_horizon hν hT hid δ
  have hf : ∀ t ∈ Icc (0 : ℝ) δ, ∀ p, projection (m : ℝ) (realize m (field (R p).force t)) ∈
      ambient (evolution K hν m g δ) hid' := by
    intro t _ p
    apply ambient_le hν hT hid hid'
    change projection (m : ℝ) (realize m (field (TwoPulse.family Y (W 0) (amp p) δ) t)) ∈ _
    rw [projected_force _ _ _ _ _ _ hY (hWd 0 (by norm_num))]
    let M := ambient (evolution K hν m g T) hid
    exact M.add_mem (M.smul_mem _ (M.smul_mem _ hAY)) (M.smul_mem _ (M.smul_mem _ hAZ))
  obtain ⟨V,hV,hclose⟩ := hr hδ R h₀ (force_continuous Y (W 0) m amp δ) h₁ hid' hf (ε/2) he
  refine ⟨V,?_,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro p
    have hx : FamilyPhysical.state m ((R p).state 0) ((R p).divergence 0 ⟨le_rfl,hδ.le⟩) =
        U' p := Subtype.ext (hstart p)
    exact hx ▸ hV p
  · intro p
    have hu' : ‖realize m (u p) - realize m (v p)‖ < ρ := by
      rw [huU,hvU,← dist_eq_norm]
      exact (ContinuousMap.dist_lt_iff hρ).mp hU' p
    have ht := hnear δ hδ hlen p (u p) (hu p) hu'
    change dist (V p).val ((U p).val + amp p • realize m (W 1)) < ε
    rw [← hvU]
    apply (dist_triangle _ (realize m ((R p).state δ)) _).trans_lt
    rw [dist_eq_norm,dist_eq_norm]
    exact (add_lt_add (hclose p) ht).trans_eq (add_halves _)

end ControlFoundations.SmoothFamily
