module
public import SingleControl.Theorems.CycleSignal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separate compact support on the two sides of a silent cut -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}


theorem left_smooth (h : ContDiff ℝ ∞ α) (ht : t ∉ tsupport α) :
    ContDiff ℝ ∞ ((Iio t).indicator α) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_trichotomy x t with hx|rfl|hx
  · refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · refine (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
    change α y = 0 at hy
    simp [indicator,hy]
  · refine (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact indicator_of_notMem (show y ∉ Iio t from (show t < y from hy).not_gt) α

theorem split_silent (h : Piece a d 0 e α) (ha : 0 ≤ a)
    (ht : t ∈ Ioo a d) (hs : t ∉ tsupport α) (hp : Pulse.primitive α t = σ) :
    ∃ l r, α = l+r ∧ Piece a t σ (e+e) l ∧ Piece t d (-σ) (e+e) r := by
  let l := (Iio t).indicator α
  let r := α-l
  have hl := left_smooth h.smooth hs
  have hr : ContDiff ℝ ∞ r := h.smooth.sub hl
  have hsum : α = l+r := (add_sub_cancel _ _).symm
  have he : 0 ≤ e := (abs_nonneg _).trans
    (h.bound t ⟨ha.trans ht.1.le,ht.2.le⟩)
  have hl₀ : tsupport l ⊆ tsupport α := by
    apply closure_mono
    intro x hx
    by_contra he
    exact hx (by simp [l,indicator,Function.notMem_support.mp he])
  have hr₀ : tsupport r ⊆ tsupport α := by
    apply closure_mono
    intro x hx
    by_contra he
    exact hx (by simp [r,l,indicator,Function.notMem_support.mp he])
  have hl₁ : tsupport l ⊆ Iic t := by
    refine closure_minimal ?_ isClosed_Iic
    intro x hx
    exact le_of_not_gt fun h' => hx (indicator_of_notMem (show x ∉ Iio t from h'.not_gt) α)
  have hr₁ : tsupport r ⊆ Ici t := by
    refine closure_minimal ?_ isClosed_Ici
    intro x hx
    by_contra he
    have hx' : x ∈ Iio t := lt_of_not_ge he
    exact hx (by simp [r,l,hx'])
  have hlt : tsupport l ⊆ Ioo a t := fun x hx =>
    ⟨(h.support (hl₀ hx)).1,lt_of_le_of_ne (hl₁ hx) (fun eq => hs (eq ▸ hl₀ hx))⟩
  have hrt : tsupport r ⊆ Ioo t d := fun x hx =>
    ⟨lt_of_le_of_ne (hr₁ hx) (fun eq => hs (eq.symm ▸ hr₀ hx)),(h.support (hr₀ hx)).2⟩
  have pl (x : ℝ) (hx : x ∈ Icc 0 t) : Pulse.primitive l x = Pulse.primitive α x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro y hy
    rcases (hy.2.trans hx.2).eq_or_lt with rfl|hlt'
    · simp [l,image_eq_zero_of_notMem_tsupport hs]
    exact indicator_of_mem (show y ∈ Iio t from hlt') α
  have hpt := pl t ⟨ha.trans ht.1.le,le_rfl⟩
  have hpl : Piece a t σ e l := by
    refine ⟨hl,IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) hl₀,hlt,hpt.trans hp,?_⟩
    intro x hx
    rw [pl x hx]
    exact h.bound x ⟨hx.1,hx.2.trans ht.2.le⟩
  have hpr (x) : Pulse.primitive r x = Pulse.primitive α x - Pulse.primitive l x := by
    rw [hsum,Mesh.primitive_sum hl.continuous hr.continuous,add_sub_cancel_left]
  refine ⟨l,r,hsum,{hpl with bound := fun x hx => (hpl.bound x hx).trans (le_add_of_nonneg_right he)},
    hr,IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) hr₀,hrt,?_,?_⟩
  · rw [hpr,h.total,hpl.post ht.2.le,zero_sub]
  intro x hx
  rw [hpr]
  refine (abs_sub _ _).trans (add_le_add (h.bound _ hx) ?_)
  rcases le_total x t with hx'|hx'
  · exact hpl.bound _ ⟨hx.1,hx'⟩
  rw [hpl.post hx',← hpl.total]
  exact hpl.bound _ ⟨ha.trans ht.1.le,le_rfl⟩

end SingleControl.ClearanceBridge.Vary.Common
