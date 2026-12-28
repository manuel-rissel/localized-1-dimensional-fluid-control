module

public import SingleControl.Theorems.RankTransportSweep

/-! # Simultaneous periodic representatives and iteration over signed times -/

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

theorem short_periodic_invariance (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (ho : IsOpen ω) (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (d : Data ω) (s : Source ω) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p : scalars, smoothImage p ∈ periodicSpace M d →
      smoothImage (U _ (source_div s) t p) ∈ periodicSpace M d := by
  let N := periodicSpace M d
  let b := Module.finBasis ℝ (ℝ × ℝ)
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      smoothImage (U _ (source_div s) t (family d (b i))) ∈ N :=
    eventually_all.mpr fun i => short_periodic_curl hc hM ho hl d s (bump_support d (b i))
  filter_upwards [hall] with t ht
  have hfamily (a : ℝ × ℝ) : smoothImage (U _ (source_div s) t (family d a)) ∈ N := by
    rw [← b.sum_repr a,map_sum,map_sum,map_sum]
    apply N.sum_mem
    intro i _
    rw [map_smul,map_smul,map_smul]
    exact N.smul_mem _ (ht i)
  intro p hp
  obtain ⟨a,ha⟩ := mem_enlarged.mp hp
  have he : smoothImage (p - family d a) ∈ M := by rw [map_sub]; exact ha
  have hm : M ≤ N := sub_enlarged _ _
  have hh := hm (periodic_vorticities hM hs hl s t he)
  rw [map_sub,map_sub] at hh
  simpa only [sub_add_cancel] using N.add_mem hh (hfamily a)

theorem periodic_iteration (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (ho : IsOpen ω) (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (d : Data ω) (s : Source ω) (t : ℝ) {p : scalars}
    (hp : smoothImage p ∈ periodicSpace M d) :
    smoothImage (U _ (source_div s) t p) ∈ periodicSpace M d := by
  have h := short_periodic_invariance hc hM ho hs hl d s
  obtain ⟨n,hn,hstep⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually h)).exists
  have hi (k : ℕ) : smoothImage (U _ (source_div s) ((k:ℝ)*(t/n)) p) ∈ periodicSpace M d := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_mul,U_zero] using hp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,U_add]
      exact hstep _ ih
  have hne : (n:ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ hne] using hi n

end SingleControl.Theorems.RankTransport
