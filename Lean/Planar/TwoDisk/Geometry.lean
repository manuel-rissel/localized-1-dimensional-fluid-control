module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Arc
public import Planar.TwoDisk.Rule

/-! # From two closed disks in a common half-disk to the separation inequalities -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}

open Passage
open scoped ComplexConjugate Real
variable {q d α β y w : ℂ} {x : Plane}
local notation "τ" => Planar.Rotations.turn

variable {m n : ℂ} {A M C : Plane → Plane} {E : Submodule ℝ (Plane → Plane)}

/-- The two closed disks and the common open half-disk of Theorem 5.3. -/
structure Geometry (m n : ℂ) (b R L : ℝ) : Prop where
  radius : 0 < R
  bound : R ≤ b
  orbit : ‖n‖ = ‖m‖
  apart : Disjoint (closedBall n b) (closedBall m b)
  half : ∃ ℓ : ℂ →ₗ[ℝ] ℝ, ∀ x ∈ closedBall m b ∪ closedBall n b, ‖x‖ < L ∧ 0 < ℓ x

theorem closed_separation (h : Disjoint (closedBall n b) (closedBall m b)) : 2*b < ‖n-m‖ := by
  by_contra! he
  let x := (1/2 : ℝ) • (n+m)
  have hm : x ∈ closedBall m b := by
    rw [mem_closedBall,dist_eq_norm,show x-m = (1/2 : ℝ) • (n-m) by simp only [x,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]; ring,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  have hn : x ∈ closedBall n b := by
    rw [mem_closedBall,dist_eq_norm,show x-n = (1/2 : ℝ) • (m-n) by simp only [x,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]; ring,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),norm_sub_rev]
    linarith
  exact Set.disjoint_left.mp h hn hm

theorem Geometry.separation (g : Geometry m n b R L) : 2*b < ‖n-m‖ := closed_separation g.apart

theorem Geometry.opposite (g : Geometry m n b R L) : 2*b < ‖n+m‖ := by
  obtain ⟨ℓ,hℓ⟩ := g.half
  rw [← sub_neg_eq_add]
  apply closed_separation
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hm : -x ∈ closedBall m b := by
    rw [mem_closedBall,dist_eq_norm,show -x-m = -(x- -m) by ring,norm_neg,← dist_eq_norm]
    exact hy
  have h := (hℓ (-x) (.inl hm)).2
  rw [map_neg] at h
  linarith [(hℓ x (.inr hx)).2]

theorem Geometry.positive (g : Geometry m n b R L) : 0 < b := g.radius.trans_le g.bound
theorem Geometry.far (g : Geometry m n b R L) : b < ‖m‖ :=
  (equal_radii g.positive g.orbit g.separation).1

theorem Geometry.room (g : Geometry m n b R L) : ‖m‖+b < L := by
  obtain ⟨ℓ,hℓ⟩ := g.half
  have hm := g.positive.trans g.far
  have hd := div_pos g.positive hm
  have hs : (1+b/‖m‖) • m ∈ closedBall m b := by
    rw [mem_closedBall,dist_eq_norm,add_smul,one_smul,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos hd,div_mul_cancel₀ _ hm.ne']
  have h := (hℓ _ (.inl hs)).1
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+b/‖m‖),add_mul,
    one_mul,div_mul_cancel₀ _ hm.ne'] at h

theorem Geometry.large (g : Geometry m n b R L) : 0 < L :=
  lt_trans (add_pos (g.positive.trans g.far) g.positive) g.room

theorem mem_center (hr : 0 < r) : x ∈ disk (χ q) r ↔ ‖ℭ x - q‖ < r := by
  rw [mem_disk hr,ContinuousLinearEquiv.symm_apply_apply,dist_eq_norm]

theorem Geometry.inner (g : Geometry m n b R L) (hd : ‖d‖ = ‖m‖) :
    disk (χ d) b ⊆ disk (χ 0) L := by
  apply subdisk g.positive g.large
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    dist_zero_right,hd]
  exact g.room.le

theorem disjoint_disks (hr : 0 < r) (hb : 0 < b) (hd : r+b ≤ ‖m-n‖) :
    Disjoint (disk (χ m) r) (disk (χ n) b) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h := norm_sub_le_norm_sub_add_norm_sub m (ℭ x) n
  rw [norm_sub_rev m (ℭ x)] at h
  linarith [(mem_center hr).mp hx,(mem_center hb).mp hy]

theorem Geometry.reach (g : Geometry m n b R L) :
    ∃ z₀ : ℂ, ‖z₀-n‖ = 7*(R/8) ∧ ∀ z : ℂ, ‖z-z₀‖ < 3*(R/8) →
      Rotations.Reach (allowed m n b) n (R/8) z :=
  reach_disk (by linarith [g.radius]) (by linarith [g.bound]) g.orbit g.separation g.opposite

theorem Geometry.core (g : Geometry m n b R L) (hd : d ∈ allowed m n b) :
    disk (χ d) R ⊆ disk (χ 0) L := by
  obtain ⟨α,hα,rfl,_⟩ := hd
  exact (subdisk_same g.radius g.bound).trans (g.inner (by rw [norm_mul,hα,one_mul]))

end Planar.Interior.TwoDisk
