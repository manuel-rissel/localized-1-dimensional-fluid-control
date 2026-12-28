module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedTransport
public import ControlFoundations.AdjointEvolutionPath
public import ControlFoundations.AdjointEvolutionBound
public import ControlFoundations.AdjointReferenceUniform

/-!
# Availability under homogeneous linearized Euler evolution

For an available solenoidal field Y, the extra available direction B(Y)
compensates for convection along the returning clock. A compact family
of amplitudes is realized in the presence of the prescribed force.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.AdjointEvolution

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic PhysicalForcedReference
open ReturnClock ForcedEvolution Families ForcedSpace
open PhysicalObservations (strong mem_strong_iff)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1000000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {ν : ℝ} {m : ℕ}

theorem transport_returns (hν : 0 < ν) (hm : 1 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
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
  obtain ⟨B,hB,hbound⟩ := limits hν (m+3+3) (by omega) Y hY W ⟨hWd,hW⟩
  obtain ⟨_,_,hlim⟩ := limits hν (m+3) (by omega) Y hY W ⟨hWd,hW⟩
  refine ⟨B+1,by positivity,?_⟩
  intro v hv ε hε
  let R := fun p : K => reference hν Y (W 0) v hv (amp p)
  have hhigh (p : K) : ∀ᶠ δ in 𝓝[>] 0, ∀ t ∈ Icc 0 δ,
      δ * ‖realize (m+3+3) ((R p δ).state t)‖ ≤ B :=
    (hbound v hv (amp p)).2
  have hinit (p q : K) (δ : ℝ) : (R p δ).state 0 = (R q δ).state 0 := by
    simp only [R,reference_initial]
  obtain ⟨C,hC,hforce⟩ := force_error_bound hν (m+3) Y (W 0) v hv
  obtain ⟨ρ,hρ,hfull⟩ := PairedUniform.high (amp := amp) hν (m+3) (by omega) R B hB
    hinit hhigh ⟨C,hC,fun p q => hforce (amp p) (amp q)⟩ amp.continuous
  obtain ⟨σ,hσ,hend⟩ := AdjointReference.uniform_endpoint hν (m+3) (by omega) R B hB
    hinit hhigh amp ⟨C,hC,fun p q => hforce (amp p) (amp q)⟩
    (fun p => realize (m+3) v + amp p • realize (m+3) (W 1))
    (continuous_const.add (amp.continuous.smul continuous_const))
    (fun p => (hlim v hv (amp p)).1) hε
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min ρ σ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hρ hσ))
  filter_upwards [eventually_mem_nhdsWithin,hsmall] with δ hδ hδ'
  change 0 < δ at hδ
  intro p
  refine ⟨hfull δ hδ (hδ'.trans_le (min_le_left _ _)) p, ?_⟩
  have hs := hend δ hδ (hδ'.trans_le (min_le_right _ _)) p
  rw [← map_smul, ← map_add, ← map_sub] at hs
  rw [dist_eq_norm, ← map_smul, ← map_add, ← map_sub]
  exact (PhysicalFreeBounds.realize_norm_mono (show m ≤ m+3 by omega) _).trans_lt hs

/-- Transport of a continuous family of amplitudes by a smooth
Euler background, with the prescribed force present on every time step. -/
theorem transport_mem [T2Space K] (e : Evolution C(K,phase m))
    (hν : 0 < ν) (hm : 1 ≤ m) (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ)
    (H : Model e hν D Q) (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hBY : selfConvection m Y (smooth _) (periodic _) ∈ ambient e H.idle)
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
  obtain ⟨B,hB,hret⟩ := transport_returns hν hm Y W hY hWd hW amp
  apply PairedRapid.relates e hν hm D Q H _ _ B hB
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
    force_continuous Y (W 0) m amp δ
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
    change projection (m : ℝ) (realize m (field (family Y (W 0) (amp p) δ) t)) ∈ _
    rw [projected_force _ _ _ _ _ _ hY (hWd 0 (by norm_num))]
    let M := ambient e H.idle
    exact M.add_mem
      (M.add_mem (M.smul_mem _ (M.smul_mem _ hAY)) (M.smul_mem _ (M.smul_mem _ hAZ)))
      (M.smul_mem _ (M.smul_mem _ hBY))

/-- Invariance of the space of available smooth vectors under the
homogeneous linearized evolution for any time in the unit interval. -/
theorem S_mem [T2Space K] (e : Evolution C(K,phase m))
    (hν : 0 < ν) (hm : 1 ≤ m) (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ)
    (H : Model e hν D Q) (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (hBY : selfConvection m Y (smooth _) (periodic _) ∈ ambient e H.idle)
    (hAY : realize m Y ∈ ambient e H.idle)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (hAv : realize m v ∈ ambient e H.idle)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    realize m (S Y hY v t) ∈ ambient e H.idle := by
  let W := fun s : ℝ => S Y hY v (t*s)
  have hB : selfConvection m (t • Y : SmoothField) (smooth _) (periodic _) ∈ ambient e H.idle := by
    have he : selfConvection m (t • Y : SmoothField) (smooth _) (periodic _) =
        t^2 • selfConvection m Y (smooth _) (periodic _) :=
      selfConvection_smul m Y (smooth _) (periodic _) t
    rw [he]
    exact (ambient e H.idle).smul_mem _ hBY
  have hY' : realize m (t • Y) ∈ ambient e H.idle := by
    rw [map_smul]
    exact (ambient e H.idle).smul_mem _ hAY
  have he : W 1 = S Y hY v t := by simp only [W,mul_one]
  rw [← he]
  refine transport_mem e hν hm D Q H (t • Y) W (solenoidalFields.smul_mem _ hY)
    hB hY' ?_ (fun _ _ => S_solenoidal Y hY v _) ?_ ?_
  · simpa only [W,mul_zero,S_initial Y hY v hv] using hAv
  · intro n s hs
    have hts : t*s ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩
    have h := (S_hasDerivAt Y hY v hv n (t*s) hts).scomp s ((hasDerivAt_id' s).const_mul t)
    rw [mixed_smul n Y (W s) t]
    simpa only [Function.comp_def,W,mul_one,smul_neg] using h
  · rw [he,S_mean]
    exact (PhysicalControlMomentum.momentum_realize_zero_iff m v).mp (momentum_zero hAv)

end ControlFoundations.AdjointEvolution

