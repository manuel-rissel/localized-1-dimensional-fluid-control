module

public import Planar.DiskControl.Tracking

/-! # Recovery of the missing coordinate by two jumps -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Multiple
open Seed (Advance)
variable {K : Type} [MetricSpace K] [CompactSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {ν T b : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Passage
open WallEvolution (state)
variable {U V : Data Ω} {dom : Domain Ω Γ} {L : Solenoidal Ω →L[ℝ] ℝ}
  {δ : ℝ} {X₀ : C(K,X Ω)}

/-- The first jump puts every incoming state on the circular reference
motion. After free evolution, the second jump removes the reference
motion while preserving the error. Both jumps are energy limits. -/
theorem two_jumps (h : Pair dom (universal w) L U V) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hx : X₀ ∈ family K ν T y F w)
    (hmild : ∀ a : ℝ, |a| < δ → mild ν a U) (A : C(K,ℝ)) (ha : ‖A‖ < δ) :
    project K Ω X₀ + A • ContinuousMap.const K (energy Ω (state dom V)) ∈
      reached (family K ν T y F w) := by
  let D := family K ν T y F w
  let J := project K Ω
  let z := energy Ω (state dom V)
  let H := A • ContinuousMap.const K z
  have ha' (k : K) : |A k| < δ := by
    rw [← Real.norm_eq_abs]
    exact (A.norm_coe_le_norm k).trans_lt ha
  obtain ⟨I,hI,he⟩ := earlier dom hν hT hf hx
  obtain ⟨m,hm⟩ := hI.exists_bound_of_continuousOn
    (L.continuous.comp (energy Ω).continuous).continuousOn
  rw [← (closed D).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he' := half_pos hε
  obtain ⟨η,hη,hj⟩ := Metric.continuousAt_iff.mp (J.continuous.continuousAt (x := X₀)) (ε/2) he'
  have hb₀ : ∀ᶠ b in 𝓝[<] T, 0 < b ∧ b < T :=
    ((eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨b,⟨hb,hbt⟩,⟨B,hB,hbi,hbx⟩,ht⟩ :=
    (hb₀.and ((he η hη).and (tracking h hν hT hf m δ _ he'))).exists
  have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  let M := L.compLeftContinuous ℝ K (J B)
  let P := launch dom U V ν (T-b) A M
  let Q := launch dom U V ν (T-b) A (M+A)
  have hp : J P ∈ reached (family K ν b y F w) :=
    h.coord.same (universal_le hν hb y hfb) (actual hB)
      (fun k => launch_eq h _ _ _ M k)
  obtain ⟨R,hR,hr⟩ := coast dom hν hb hbt hf hp
  have hclose : dist (J R) (J Q) < ε/2 := by
    apply (ContinuousMap.dist_lt_iff he').mpr
    intro k
    have hmk : |M k| ≤ m := by
      rw [← Real.norm_eq_abs]
      exact hm _ (hbi (mem_range_self k))
    exact ht _ _ hmk (ha' k) (hmild _ (ha' k)) _ (hr k)
  have hs : J B + H + (J R - J Q) ∈ reached D := by
    apply h.coord.same (universal_le hν hT y hf) (lift hR)
    intro k
    change L (energy Ω (B k) + A k • energy Ω (state dom V) +
      (energy Ω (R k) - energy Ω (launch dom U V ν (T-b) A (M+A) k))) = _
    rw [map_add,map_add,map_smul,map_sub,h.coord.unit,smul_eq_mul,mul_one,launch_eq h,
      ContinuousMap.add_apply]
    change M k + A k + (L (energy Ω (R k)) - (M k + A k)) = _
    rw [add_sub_cancel]
    rfl
  refine ⟨_,hs,?_⟩
  change dist (J X₀ + H) (J B + H + (J R - J Q)) < ε
  rw [dist_comm]
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro k
  have hq := (ContinuousMap.dist_lt_iff he').mp hclose k
  have hj' := (ContinuousMap.dist_lt_iff he').mp (hj hbx) k
  change dist (J B k + H k + (J R k - J Q k)) (J X₀ k + H k) < ε
  refine (dist_triangle _ (J B k + H k) _).trans_lt ?_
  rw [dist_add_right,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm]
  exact (add_lt_add hq hj').trans_eq (add_halves ε)

theorem energy_full (h : Pair dom (universal w) L U V) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω)) (Y : C(K,Solenoidal Ω)) :
    Y ∈ reached (family K ν T y F w) := by
  obtain ⟨δ,hδ,hmild⟩ := mild_small ν U
  exact h.coord.full_of_small (universal_le hν hT y hf)
    (Multiple.nonempty dom hν hT hf y w) hδ
    (fun _ hx => two_jumps h hν hT hf hx hmild) Y

end Planar.Interior.DiskControl
