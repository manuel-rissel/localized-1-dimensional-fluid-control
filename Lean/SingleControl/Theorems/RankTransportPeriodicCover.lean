module

public import SingleControl.Theorems.RankTransportPeriodicInvariant

/-! # Passive transport on the torus by actual pullbacks -/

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

open AdjointPush (push push_hasDerivAt push_zero push_neg_left lie push_tsupport)

/-- The curl of the pushed one-form is exactly the passive scalar. -/
theorem passive_formula (hY : Y ∈ solenoidalFields) (F : SmoothField) (t : ℝ) (x : ℝ × ℝ) :
    (curl (push Y t F)).val x =
      (curl F).val (PeriodicForwardFlow.flow (AdjointPush.field Y) (-t) x) :=
  AdjointScalar.curl_push Y F hY t x

/-- Use the opposite sign of time to cancel the advection part of the
linearised evolution. Curl is continuous from H¹ to L². -/
theorem passive_derivative (hY : Y ∈ solenoidalFields) (F : SmoothField) (t : ℝ) :
    HasDerivAt (fun r => smoothImage (curl (push Y (-r) F)))
      (smoothImage (transport Y (curl (push Y (-t) F)))) t := by
  let W := fun r => push Y (-r) F
  have hd : HasDerivAt (fun r => ofSmooth (0+1) (W r))
      (ofSmooth (0+1) (lie Y (W t))) t := by
    apply FlowSobolevGenerator.hasDerivAt_of_ambient
    change HasDerivAt (fun r => realize (0+1) (W r)) (realize (0+1) (lie Y (W t))) t
    have hh := (push_hasDerivAt (0+1) Y F (-t)).scomp t ((hasDerivAt_id' t).neg)
    simpa only [Function.comp_def,neg_one_smul,neg_neg,W] using hh
  let D := (ambient 0).comp (RealCurl.curl 0)
  have h := D.hasFDerivAt.comp_hasDerivAt t hd
  simp only [D,Function.comp_def,ContinuousLinearMap.comp_apply,RealCurl.curl_ofSmooth,ambient_ofSmooth] at h
  rw [transport_lie _ _ hY]
  rw [hasDerivAt_iff_tendsto] at h ⊢
  exact h

theorem periodic_passive (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (d : Data ω) (s : Source ω) (F : SmoothField)
    (hf : smoothImage (curl F) ∈ periodicSpace M d) (t : ℝ) :
    smoothImage (curl (push (lerayField (source s)) (-t) F)) ∈ periodicSpace M d := by
  let Z := lerayField (source s)
  let f := fun r => curl (push Z (-r) F)
  let N := periodicSpace M d
  have hN : IsClosed (N : Set periodicL2) := enlarged_closed hc _
  have hd (r : ℝ) : ∃ w ∈ N, HasDerivAt
      (fun u => smoothImage (U _ (source_div s) u (f u))) w r := by
    have he := signed_moving (source_div s)
      (q := f) (passive_derivative (source_div s) F r)
    have ha : transport Z (f r) + scalarRate Z (f r) =
        -transport (velocity (f r)) (curl Z) := by unfold scalarRate; abel
    rw [ha] at he
    refine ⟨_,periodic_linearized hc hM hs hl d s r ?_,he⟩
    rw [map_neg]
    exact N.neg_mem (local_coupling hM hl d s _)
  have hh : smoothImage (U _ (source_div s) t (f t)) ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    refine (constant_class hN hd t).trans ((Submodule.Quotient.mk_eq_zero N).mpr ?_)
    rw [U_zero]
    simpa only [f,neg_zero,push_zero] using hf
  have h := periodic_linearized hc hM hs hl d s (-t) hh
  rw [U_inv] at h
  exact h

/-- Propagate the finite family along all finite words and split any
global vector test by the smooth partition subordinate to the orbit cover. -/
theorem periodic_cover (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (ho : IsOpen ω) (hn : ω.Nonempty) (d : Data ω) (F : SmoothField) :
    smoothImage (curl F) ∈ periodicSpace M d := by
  refine AdjointCover.globalization ho hn
    (fun G => smoothImage (curl G) ∈ periodicSpace M d) ?_ ?_ ?_ F
  · intro G H hG hH
    rw [map_add,map_add]
    exact (periodicSpace M d).add_mem hG hH
  · exact fun _ hG => localized_curl hM hl d hG
  intro s t G
  refine ⟨push (lerayField (source s)) t G,?_,?_⟩
  · rw [push_tsupport,AdjointTests.source_velocity]
    exact Subset.rfl
  intro h
  have he := periodic_passive hc hM hs hl d s _ h t
  rwa [push_neg_left] at he

end SingleControl.Theorems.RankTransport
