module
public import SingleControl.Theorems.CycleDivision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Flattening a primitive at a common intermediate level -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}


/-- A smooth cutoff of negligible mass that is identically one near κ.
We apply it to the primitive of the actual control. -/
structure Mask (κ δ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1
  plateau : χ =ᶠ[𝓝 κ] 1
  left : ∀ x ≤ 0, Pulse.primitive χ x = 0
  bound : ∀ x, Pulse.primitive χ x ∈ Icc 0 δ

theorem Mask.exists (hδ : 0 < δ) (hk : δ < κ) : ∃ χ, Mask κ δ χ := by
  let g : ContDiffBump κ := ⟨δ/4,δ/2,by linarith,by linarith⟩
  let u := κ-δ/2
  let v := κ+δ/2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huv : u ≤ v := by dsimp [u,v]; linarith
  have hi (x y) : IntervalIntegrable g volume x y := g.continuous.intervalIntegrable x y
  have hL (x) (hx : x ≤ u) : Pulse.primitive g x = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro z hz
    have hz' := hz.2.trans (max_le hu hx)
    apply g.zero_of_le_dist
    rw [Real.dist_eq]
    exact le_trans (show δ/2 ≤ -(z-κ) by dsimp [u] at hz'; linarith) (neg_le_abs _)
  have hR (x) (hx : v ≤ x) : Pulse.primitive g x = Pulse.primitive g v := by
    have hz : (∫ s in v..x, g s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le hx]
      intro z hz
      apply g.zero_of_le_dist
      rw [Real.dist_eq]
      exact le_trans (show δ/2 ≤ z-κ by dsimp [v] at hz; linarith [hz.1]) (le_abs_self _)
    rw [between g.continuous] at hz
    exact sub_eq_zero.mp hz
  have hM (x) (hx : x ∈ Icc u v) : Pulse.primitive g x ∈ Icc 0 δ := by
    have he : (∫ t in u..x, g t) = Pulse.primitive g x := by
      rw [between g.continuous,hL u le_rfl,sub_zero]
    rw [← he]
    refine ⟨intervalIntegral.integral_nonneg_of_forall hx.1 g.nonneg',?_⟩
    refine (intervalIntegral.integral_mono_on hx.1 (hi u x)
      (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => g.le_one)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    have hx' := hx.2
    dsimp [u,v] at *
    linarith
  refine ⟨g,⟨g.contDiff,fun _ => ⟨g.nonneg,g.le_one⟩,g.eventuallyEq_one,
    fun x hx => hL x (hx.trans hu),?_⟩⟩
  intro x
  rcases le_total x u with hx|hx
  · rw [hL x hx]
    exact ⟨le_rfl,hδ.le⟩
  rcases le_total x v with hv|hv
  · exact hM _ ⟨hx,hv⟩
  rw [hR x hv]
  exact hM _ ⟨huv,le_rfl⟩

/-- The new primitive is flat near κ and fixes nonpositive levels. -/
def flatten (χ : ℝ → ℝ) (x : ℝ) := x - Pulse.primitive χ x

def trim (χ α : ℝ → ℝ) (t : ℝ) := (1 - χ (Pulse.primitive α t)) * α t

theorem Mask.flatten_left (h : Mask κ δ χ) (ht : t ≤ 0) : flatten χ t = t := by
  rw [flatten,h.left t ht,sub_zero]

theorem Mask.flatten_le (h : Mask κ δ χ) (x : ℝ) : flatten χ x ≤ x :=
  sub_le_self _ (h.bound x).1

theorem Mask.flatten_abs (h : Mask κ δ χ) (x : ℝ) : |flatten χ x| ≤ |x| := by
  rcases le_total x 0 with hx|hx
  · rw [h.flatten_left hx]
  have hp : Pulse.primitive χ x ≤ x := by
    refine (intervalIntegral.integral_mono_on hx (h.smooth.continuous.intervalIntegrable 0 x)
      (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => (h.range t).2)).trans ?_
    simp
  rw [abs_of_nonneg (show 0 ≤ flatten χ x from sub_nonneg.mpr hp),abs_of_nonneg hx]
  exact h.flatten_le x

theorem Mask.level (h : Mask κ δ χ) (hk : δ < κ) :
    0 < flatten χ κ ∧ flatten χ κ ≤ κ :=
  ⟨sub_pos.mpr ((h.bound κ).2.trans_lt hk),h.flatten_le _⟩

theorem Mask.smooth_trim (h : Mask κ δ χ) (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (trim χ α) :=
  (contDiff_const.sub (h.smooth.comp (primitive_smooth hα))).mul hα

theorem trim_support (χ α : ℝ → ℝ) : tsupport (trim χ α) ⊆ tsupport α :=
  tsupport_mul_subset_right (f := fun t => 1 - χ (Pulse.primitive α t))

theorem Mask.silent (h : Mask κ δ χ) (hα : Continuous α) (ht : Pulse.primitive α t = κ) :
    t ∉ tsupport (trim χ α) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hp : Tendsto (Pulse.primitive α) (𝓝 t) (𝓝 κ) := ht ▸ (primitive_cont hα).tendsto t
  filter_upwards [hp.eventually h.plateau] with x hx
  change χ (Pulse.primitive α x) = 1 at hx
  simp [trim,hx]

theorem Mask.primitive_trim (h : Mask κ δ χ) (hα : ContDiff ℝ ∞ α) (t : ℝ) :
    Pulse.primitive (trim χ α) t = flatten χ (Pulse.primitive α t) := by
  have hd (x : ℝ) : HasDerivAt (fun y => flatten χ (Pulse.primitive α y)) (trim χ α x) x := by
    have hp := primitive_deriv hα.continuous x
    have hh := hp.sub ((primitive_deriv h.smooth.continuous _).comp x hp)
    rw [trim,sub_mul,one_mul]
    exact hh
  unfold Pulse.primitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((h.smooth_trim hα).continuous.intervalIntegrable _ _)]
  simp [flatten,Pulse.primitive]

end SingleControl.ClearanceBridge.Vary.Common
