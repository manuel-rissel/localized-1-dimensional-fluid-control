module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.ReverseArc
public import ScalarForcing.CoastExistence

/-!
# Inserting an arbitrary available direction along an Euler trajectory

Assume both endpoints of an Euler path are available. The path need
not be periodic. The reversed path cancels the affine endpoint map, including
the viscous term. Inserting a finite pulse into the forward motion then
retains the action of the homogeneous linearization on this pulse.
The proof applies to compact families and measures errors in a Sobolev
norm. Constant paths with a nonzero self-interaction are treated by
ControlFoundations.AdjointEvolution.transport_mem.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set Families ForcedSpace ForcedEvolution Insertion
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace PhysicalMean
open PhysicalObservations (strong mem_strong_iff)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1100000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ} {ν : ℝ}
    {e : Evolution C(K,phase m)} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}

/-- The homogeneous linearization preserves the zero Fourier coefficient. -/
theorem homogeneous_mean {τ : ℝ} {Y Z : ℝ → SmoothField}
    (hτ : 0 ≤ τ) (hY : ∀ t ∈ Icc (0:ℝ) τ, Y t ∈ solenoidalFields)
    (hZ : Coast.Homogeneous τ Y Z) :
    physicalMean (Z τ) = physicalMean (Z 0) := by
  let P := PhysicalControlMomentum.momentum 0
  have hd : ∀ t ∈ Icc (0:ℝ) τ, HasDerivAt (fun r => P (realize 0 (Z r))) 0 t := by
    intro t ht
    have h := P.hasFDerivAt.comp_hasDerivAt t (hZ.deriv 0 t ht)
    have hz : P (CoreTransportSobolev.projectedMixed 0 (Y t) (Z t)
        (smooth _) (smooth _) (periodic _) (periodic _)) = 0 :=
      ActuatorMean.projectedMixed_mean_zero 0 (Y t) (Z t)
        (smooth _) (smooth _) (periodic _) (periodic _) (hY _ ht) (hZ.sol _ ht)
    simpa only [Function.comp_def,map_neg,hz,neg_zero] using h
  have hc : ContinuousOn (fun r => P (realize 0 (Z r))) (Icc 0 τ) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hc
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩) (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hi
  exact PhysicalControlMomentum.physicalMean_eq_of_momentum_eq 0 _ _ (sub_eq_zero.mp hi.symm)

/-- A reverse passage followed by a forward passage, with a perturbation
at the specified time. The endpoints of the background need not agree. -/
theorem insert_along_path (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    {τ s : ℝ} {Y Z : ℝ → SmoothField} (hs : 0 ≤ s) (hlt : s < τ)
    (hY : Coast.Euler τ Y) (hstart : realize m (Y 0) ∈ ambient e H.idle)
    (hend : realize m (Y τ) ∈ ambient e H.idle)
    (hZ : Coast.Homogeneous (τ-s) (fun t => Y (s+t)) Z)
    (hZ₀ : realize m (Z 0) ∈ ambient e H.idle) :
    realize m (Z (τ-s)) ∈ ambient e H.idle := by
  have hτ := hs.trans_lt hlt
  have htail := sub_pos.mpr hlt
  have hmean := (homogeneous_mean htail.le (hY.tail hs).sol hZ).trans
    ((PhysicalControlMomentum.momentum_realize_zero_iff m (Z 0)).mp (momentum_zero hZ₀))
  have hexist := Coast.exists_affine D hν.le hτ hY.reverse
  let d : strong m := ⟨realize m (Z (τ-s)),(mem_strong_iff m _).mpr
    ⟨Z (τ-s),hZ.sol _ (right_mem_Icc.mpr htail.le),hmean,rfl⟩⟩
  apply (mem_ambient_iff e H.idle d).mpr
  intro U μ
  have hA := act_of_mem H.idle (hY.sol _ (left_mem_Icc.mpr hτ.le)) hstart
  have hBkg := act_of_mem H.idle (hY.sol _ (right_mem_Icc.mpr hτ.le)) hend
  have hIns := act_of_mem H.idle (hZ.sol _ (left_mem_Icc.mpr htail.le)) hZ₀
  apply Insertion.relates H.idle (add_pos (add_pos_of_pos_of_nonneg hτ hs) htail) hBkg.neg hBkg
  intro ε hε
  obtain ⟨ρ,hρ,hlast⟩ := step hν hm H htail (hY.tail hs) hε
  obtain ⟨η,hη,B,hB,hfirst⟩ := reverse_then_initial hν hm H hs hlt hY hA
    (by positivity : 0 < ρ/4)
  obtain ⟨V,hVf,hV,hnear⟩ := finite_affine U (lt_min (half_pos hη) (half_pos hε)) hexist
  obtain ⟨c,hcf,hc₀,hc₁⟩ := finite_amplitude μ (realize m (Z 0)) (realize m (Z (τ-s)))
    (by positivity : 0 < ρ/4) (half_pos hε)
  let G := fun q : (ℝ → SmoothField) × ℝ => fun t : ℝ => q.1 (τ-(s+t)) + q.2 • Z t
  let R := fun p : K => G (V p,c p)
  have hRf : (range R).Finite := ((hVf.prod hcf).image G).subset
    (range_subset_iff.mpr fun p => mem_image_of_mem G
      (show (V p,c p) ∈ (range V) ×ˢ (range c) from ⟨mem_range_self p,mem_range_self p⟩))
  have hR (p : K) : Coast.Affine ν (τ-s) (fun t => Y (s+t)) (R p) :=
    ((hV p).forward.tail hs).inject hZ (c p)
  have h₂ := hlast R hRf hR
  simp only [add_zero,add_sub_cancel] at h₂
  refine ⟨η,hη,fun p => V p 0,fun p => R p (τ-s),
    fun p => (hnear p).trans_le (min_le_left _ _),?_,?_⟩
  · intro p
    change dist (realize m (R p (τ-s)))
      ((U p).val + μ p • realize m (Z (τ-s))) < ε
    simp only [R,G,add_sub_cancel,sub_self,map_add,map_smul]
    exact (dist_add_add_le _ _ _ _).trans_lt
      ((add_lt_add ((dist_comm _ _).trans_lt ((hnear p).trans_le (min_le_right _ _)))
        (hc₁ p)).trans_eq (add_halves _))
  · apply Step.join (hfirst V hVf hV) h₂ (add_pos_of_pos_of_nonneg hτ hs) htail hρ hB hIns μ
    intro p
    simp only [R,G,add_zero,map_add,map_smul,dist_add_left]
    exact hc₀ p

/-- Insertion at any time, including either endpoint, for an unforced Euler path.
The input of the linearized motion is arbitrary. -/
theorem insertion_mem (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    {τ s : ℝ} {Y Z : ℝ → SmoothField} (hs : 0 ≤ s) (hle : s ≤ τ)
    (hY : Coast.Euler τ Y) (hstart : realize m (Y 0) ∈ ambient e H.idle)
    (hend : realize m (Y τ) ∈ ambient e H.idle)
    (hZ : Coast.Homogeneous (τ-s) (fun t => Y (s+t)) Z)
    (hZ₀ : realize m (Z 0) ∈ ambient e H.idle) :
    realize m (Z (τ-s)) ∈ ambient e H.idle := by
  rcases hle.eq_or_lt with he | hlt
  · rwa [he,sub_self]
  exact insert_along_path hν hm H hs hlt hY hstart hend hZ hZ₀

end ControlFoundations.ScalarForcing
