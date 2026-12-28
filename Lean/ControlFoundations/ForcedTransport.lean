module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FamilyTransport
public import ControlFoundations.PairedRapid
public import ControlFoundations.PairedUniform
public import ControlFoundations.ForcedCenters

@[expose] public section

/-!
# Transport in the presence of a prescribed force

Each smooth incoming centre admits a uniform two-pulse return over all
amplitudes in a compact parameter family. The leading coefficient in
the high-norm estimate is independent of the centre. Finitely many such
centres suffice to handle the entire incoming family in the closed space.
-/

noncomputable section

namespace ControlFoundations.ForcedSpace

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic PhysicalForcedReference
open TransportAvailability TwoPulse ReturnClock ForcedEvolution Families
open PhysicalObservations (strong mem_strong_iff)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1000000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {ν : ℝ} {m : ℕ}

theorem transport_returns (hν : 0 < ν) (hm : 2 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (amp : C(K,ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : SmoothField, ∀ hv : v ∈ solenoidalFields, ∀ ε > 0,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p : K,
        (∀ t ∈ Icc 0 δ, δ * ‖realize (m+3)
          ((reference hν Y (W 0) v hv (amp p) δ).state t)‖ ≤ B) ∧
        dist (realize m ((reference hν Y (W 0) v hv (amp p) δ).state δ))
          (realize m v + amp p • realize m (W 1)) < ε := by
  obtain ⟨B,hB,hbound⟩ := TransportHigh.uniform_leading_bound hν (m+3+3) (by omega)
    Y W hY hstat hkernel hWd hW
  refine ⟨B+1,by positivity,?_⟩
  intro v hv ε hε
  let R := fun p : K => reference hν Y (W 0) v hv (amp p)
  have hhigh (p : K) : ∀ᶠ δ in 𝓝[>] 0, ∀ t ∈ Icc 0 δ,
      δ * ‖realize (m+3+3) ((R p δ).state t)‖ ≤ B := by
    filter_upwards [eventually_mem_nhdsWithin, hbound v hv (amp p)] with δ hδ h
    obtain ⟨M,_,hM,hb⟩ := h
    intro t ht
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hb t ht) (le_of_lt (show 0 < δ from hδ))).trans hM
  obtain ⟨C,hC,hforce⟩ := UniformTransport.force_error_bound hν (m+3) Y (W 0)
  obtain ⟨ρ,hρ,hfull⟩ := PairedUniform.high (amp := amp) hν (m+3) (by omega) R B hB
    (fun _ _ _ => by simp only [R,reference_initial]) hhigh
    ⟨C,hC,by
      intro p q δ hδ
      rw [Real.dist_eq,mul_comm C]
      exact hforce δ hδ v v hv hv _ _⟩ amp.continuous
  obtain ⟨σ,hσ,hend⟩ := UniformTransport.endpoint_near hν (m+3) (by omega)
    Y W hY hstat hkernel hWd hW (fun _ : K => v) (fun _ => hv) amp continuous_const
    amp.continuous hε
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min ρ σ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hρ hσ))
  filter_upwards [eventually_mem_nhdsWithin,hsmall] with δ hδ hδ'
  change 0 < δ at hδ
  intro p
  refine ⟨hfull δ hδ (hδ'.trans_le (min_le_left _ _)) p, ?_⟩
  have hs := hend δ hδ (hδ'.trans_le (min_le_right _ _)) p v hv (by simpa using hσ)
  rw [← map_smul, ← map_add, ← map_sub] at hs
  rw [dist_eq_norm, ← map_smul, ← map_add, ← map_sub]
  exact (PhysicalFreeBounds.realize_norm_mono (show m ≤ m+3 by omega) _).trans_lt hs

/-- Transport of a continuous family of amplitudes by a stationary
Euler field, with the prescribed force present on every time step. -/
theorem transport_mem [T2Space K] (e : Evolution C(K,phase m))
    (hν : 0 < ν) (hm : 2 ≤ m) (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ)
    (H : Model e hν D Q) (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hAY : realize m Y ∈ ambient e H.idle)
    (hAZ : realize m (W 0) ∈ ambient e H.idle)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (hz : PhysicalMean.physicalMean (W 1) = 0) :
    realize m (W 1) ∈ ambient e H.idle := by
  let d : strong m := ⟨realize m (W 1),(mem_strong_iff m _).mpr
    ⟨W 1,hWd 1 (by norm_num),hz,rfl⟩⟩
  apply (mem_ambient_iff _ H.idle d).mpr
  intro U amp
  obtain ⟨B,hB,hret⟩ := transport_returns hν hm Y W hY hstat hkernel hWd hW amp
  apply PairedRapid.relates e hν (by omega) D Q H _ _ B hB
  intro ε hε
  obtain ⟨v,hv,hfin,hnear⟩ := centers U (ε/2) (half_pos hε)
  let : Finite (Set.range v) := hfin.to_subtype
  have hs (w : Set.range v) : w.val ∈ solenoidalFields := by
    obtain ⟨p,hp⟩ := w.property
    rw [← hp]
    exact hv p
  have hsmall := eventually_all.mpr
    (fun w : Set.range v => hret w.val (hs w) _ (half_pos hε))
  obtain ⟨ρ,hρ,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ'
  let R := fun p : K => reference hν Y (W 0) (v p) (hv p) (amp p) δ
  have hret' (p : K) := hr (show δ ∈ Ioo 0 ρ from ⟨hδ,hδ'⟩) ⟨v p,mem_range_self p⟩ p
  have hf : Continuous (fun z : K × Icc (0:ℝ) δ => realize m (field (R z.1).force z.2)) :=
    SmoothFamily.force_continuous Y (W 0) m amp δ
  refine ⟨R,fun p => (hret' p).1,?_,?_,hf,jumps_of_mem e H.idle R hf ?_⟩
  · intro p
    rw [show (R p).state 0 = v p from reference_initial _ _ _ _ _ _ _]
    exact (hnear p).trans (half_lt_self hε)
  · intro p
    change dist ((U p).val + amp p • realize m (W 1)) (realize m ((R p).state δ)) < ε
    have hh := dist_triangle_right ((U p).val + amp p • realize m (W 1))
      (realize m ((R p).state δ)) (realize m (v p) + amp p • realize m (W 1))
    rw [dist_add_right] at hh
    exact hh.trans_lt ((add_lt_add (hnear p) (hret' p).2).trans_eq (add_halves _))
  · intro p t _
    change projection (m : ℝ) (realize m (field (TwoPulse.family Y (W 0) (amp p) δ) t)) ∈ _
    rw [projected_force _ _ _ _ _ _ hY (hWd 0 (by norm_num))]
    let M := ambient e H.idle
    exact M.add_mem (M.smul_mem _ (M.smul_mem _ hAY)) (M.smul_mem _ (M.smul_mem _ hAZ))

end ControlFoundations.ForcedSpace
