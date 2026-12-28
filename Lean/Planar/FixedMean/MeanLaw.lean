module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Physical
public import Planar.ContinuousControls.Reach

/-! # The physical mean on an arbitrary control interval

For a family of weak solutions with mean-zero control profiles, the mean
increment on [a,b] is the integral of the prescribed force alone. In
particular a family starting with the prescribed mean at a has the
prescribed mean at b, even if the initial velocities differ.
-/

@[expose] public noncomputable section
namespace Planar.FixedMean
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization)
open Planar.Approximation.Periodic (M)
open Planar.ContinuousControls (Reach)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {K : Type*} [TopologicalSpace K]
  {G : ι → C(Torus,Plane)} {ν T a b : ℝ} {x : L2} {f : ℝ → L2}

/-- Formula (2.6) with the clock started at a general a. -/
theorem mean_increment (x : L2) (hf : MemL2Hs 0 T f) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) :
    M x f b = M x f a + realPart (∫ r in a..b, mean (f r)) := by
  have hi := ForcedMean.integrable_mean hf
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    (hi.mono_set (Icc_subset_Icc_right (hab.trans hb)))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hi.mono_set (Icc_subset_Icc ha hb))
  change realPart (mean x + ∫ r in (0:ℝ)..b, mean (f r)) =
    realPart (mean x + ∫ r in (0:ℝ)..a, mean (f r)) + _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,← add_assoc,realPart.map_add]

/-- The full physical vector law on a controlled interval, also when a = b. -/
theorem reached_mean (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0)
    (ha : 0 ≤ a) (hb : b ≤ T) {u v : K → L2} (h : Reach G ν f a b u v) (p : K) :
    mean (v p) = mean (u p) + ∫ r in a..b, mean (f r) := by
  rcases h.1.eq_or_lt with rfl|hab
  · rw [h.same,intervalIntegral.integral_same,add_zero]
  obtain ⟨_,c,hc,_,_,hw⟩ := h
  obtain ⟨w,hs,he⟩ := hw p
  have hd := sub_pos.mpr hab
  have hx : Velocity (u p) := hs.initial ▸ hs.solenoidal 0 (left_mem_Icc.mpr hd.le)
  have hb' : a+(b-a) ≤ T := by rwa [add_sub_cancel]
  have hf' := ForceCost.shift_mem hf ha hb'
  have hr' : ∀ᵐ t ∂volume.restrict (Icc 0 (b-a)), IsReal (f (a+t)) :=
    (ForceCost.translate a (b-a)).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb') hr)
  have hk : FiniteControls.Reach G ν (fun t => f (a+t)) 0 (b-a) (u p) (v p) := by
    simp only [FiniteControls.Reach,sub_zero,zero_add]
    exact ⟨c p,hc p,w,hs,he⟩
  have hm := (FiniteControls.reached_mean hd hx hf' hr' hG hk).2
  rw [intervalIntegral.integral_comp_add_left (fun t => mean (f t)) a,add_zero,add_sub_cancel] at hm
  exact hm

/-- Both endpoints belong to the corresponding affine fixed-mean fibres. -/
theorem preserve (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0)
    (ha : 0 ≤ a) (hb : b ≤ T) {u v : K → Phase}
    (h : Reach G ν f a b (fun p => realization 1 (u p).val)
      (fun p => realization 1 (v p).val))
    (h0 : ∀ p, erase (u p) + meanPath x f a = u p) :
    ∀ p, erase (v p) + meanPath x f b = v p := by
  intro p
  have h₀ := (restore_iff _ _ _ _).mp (h0 p)
  rw [restore_iff,mean_increment x hf ha h.1 hb,← h₀,average_apply,average_apply]
  have h₁ := reached_mean hf hr hG ha hb h p
  rw [h₁,realPart.map_add]

end Planar.FixedMean
