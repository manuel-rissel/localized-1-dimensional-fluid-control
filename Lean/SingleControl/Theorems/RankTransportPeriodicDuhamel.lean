module

public import SingleControl.Theorems.RankTransportPeriodicSteps

/-! # The periodic Duhamel identity on the enlarged quotient -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier PhysicalPhaseSpace
open RealSmoothSobolev hiding smoothImage
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

open AdjointSpatial (support spin support_spin spin_leray)
open AdjointMean (bump bump_support center center_eq mean_center support_center)
open AdjointTests (source source_mem source_support)
open AdjointStable (Preserves scaled_convection scaled_realize)
open LocalizedProjectedSpanning (Source)
open PhysicalMeanZeroDensity
open NormalizedLocalizedBump (Data)
open SmoothFamily (LocalForcingAvailable)

variable {M : Submodule ℝ periodicL2}

open AdjointPush (push push_zero push_tsupport)

/-- After linearised evolution is composed with passive transport of
opposite sign, the derivative is the evolved, localized source. -/
theorem periodic_duhamel (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (ho : IsOpen ω) (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (d : Data ω) (s : Source ω) (F : SmoothField) (t : ℝ) :
    let N := periodicSpace M d
    N.mkQ (smoothImage (U _ (source_div s) (-t) (curl (push (lerayField (source s)) t F)))) =
      N.mkQ (smoothImage (curl F)) := by
  intro N
  let Z := lerayField (source s)
  let f := fun r => curl (push Z (-r) F)
  have hN : IsClosed (N : Set periodicL2) := enlarged_closed hc _
  have hd (r : ℝ) : ∃ w ∈ N, HasDerivAt
      (fun u => smoothImage (U _ (source_div s) u (f u))) w r := by
    have he := signed_moving (source_div s) (q := f) (passive_derivative (source_div s) F r)
    have ha : transport Z (f r) + scalarRate Z (f r) =
        -transport (velocity (f r)) (curl Z) := by unfold scalarRate; abel
    rw [ha] at he
    refine ⟨_,periodic_iteration hc hM ho hs hl d s r ?_,he⟩
    rw [map_neg]
    exact N.neg_mem (local_coupling hM hl d s _)
  simpa only [f,Z,U_zero,neg_zero,push_zero,neg_neg] using constant_class hN hd (-t)

theorem cover_by_support (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (ho : IsOpen ω) (hn : ω.Nonempty) (d : Data ω) (F : SmoothField) :
    smoothImage (curl F) ∈ periodicSpace M d := by
  let N := periodicSpace M d
  refine AdjointCover.globalization ho hn
    (fun G => smoothImage (curl G) ∈ N) ?_ ?_ ?_ F
  · intro G H hG hH
    rw [map_add,map_add]
    exact N.add_mem hG hH
  · exact fun _ hG => localized_curl hM hl d hG
  intro s t G
  refine ⟨push (lerayField (source s)) t G,?_,?_⟩
  · rw [push_tsupport,AdjointTests.source_velocity]
    exact Subset.rfl
  intro h
  apply (Submodule.Quotient.mk_eq_zero N).mp
  exact (periodic_duhamel hc hM ho hs hl d s G t).symm.trans
    ((Submodule.Quotient.mk_eq_zero N).mpr (periodic_iteration hc hM ho hs hl d s (-t) h))

end SingleControl.Theorems.RankTransport
