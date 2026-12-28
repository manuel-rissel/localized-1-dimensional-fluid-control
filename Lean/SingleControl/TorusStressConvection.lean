module
public import SingleControl.TorusStressRecover
import Mathlib.Tactic.Linarith

/-! # Transport of the local convection condition across a flat disk -/

@[expose] public noncomputable section
namespace SingleControl.TorusStress
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open Planar.FourierControl hiding disk Supported
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open TorusSobolev (Sobolev)
open ControlFoundations.SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open Planar.Interior Shifts Moments WallEvolution
open LocalTorusForcing (toTorus)
open TwoDisk (Supported conv)
open scoped Topology ContDiff InnerProductSpace
attribute [local irreducible] TorusSobolev.HasOrder
variable {D O : Set Spatial.Plane} {z : Spatial.Plane} {r : ℝ}
  {u : Spatial.Plane → Spatial.Plane} {A : Submodule ℝ H1}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

open Periodization (shift shift_index_zero_of_norm_lt)

theorem flat (z : Spatial.Plane) (hr : 0 < r) (hs : 2*r < 1) : Flat (disk z r) := by
  have bound (x : Spatial.Plane) (hx : x ∈ disk z r) : ‖x-z‖ ≤ r := by
    have h : (x-z).1^2 + (x-z).2^2 < r^2 := hx
    rw [norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (x-z).2]) hr.le,
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (x-z).1]) hr.le⟩
  refine ⟨Shifts.disk_open _ _,?_⟩
  intro x hx y hy he
  obtain ⟨n,hn⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles x y).mp he
  have hd : ‖x-y‖ < 1 := by
    have h := norm_sub_le (x-z) (y-z)
    rw [sub_sub_sub_cancel_right] at h
    linarith [bound x hx,bound y hy]
  have h₀ : n = 0 := shift_index_zero_of_norm_lt zero_lt_one n (by
    rw [← hn,add_sub_cancel_left] at hd
    exact hd)
  simpa only [h₀,show shift 1 0 = 0 by simp [shift],add_zero] using hn.symm

theorem wrapped_iff (hr : 0 < r) (hs : 2*r < 1) :
    Convections E (disk z r) ↔ ∀ u, ∀ hu : Supported (disk z r) u, realize m (B (wrap hu)) ∈ E := by
  constructor
  · exact fun h _ hu => h _ (wrap_sol hu) ((flat z hr hs).rep hu).supp
  intro h U hU hi
  let R := (r+1/2)/2
  have hR : r < R := by unfold R; linarith
  have ho := flat z (hr.trans hR) (by unfold R; linarith)
  have hd := TwoDisk.closure_disk_small (p := z) hr hR
  obtain ⟨u,hu,he⟩ := ho.unwrap hr hd hU hi
  rw [he.unique (ho.rep (hu.mono (subset_closure.trans hd)))]
  exact h u hu


theorem pull_eq (h : Flat D)
    (hu : Supported D u) (v : X D) (he : ⇑(curl D v) =ᵐ[volume.restrict D] conv u) :
    pull h v = realize 1 (B (wrap hu)) := by
  obtain ⟨q,hq⟩ := conv_rep hu
  have hh : curl D v = q.val := by
    apply Lp.ext
    rw [← hq] at he
    exact he.trans (representative_represents q).2.2.2
  rw [pull,ContinuousLinearMap.comp_apply]
  exact (congrArg (recoverL2 h) hh).trans (recover_conv h hu q hq)

theorem mem_conv_iff (h : Flat D) (hm : m ≤ 1)
    (hu : Supported D u) (v : X D) (he : ⇑(curl D v) =ᵐ[volume.restrict D] conv u) :
    v ∈ (lifted E hm).comap (pull h).toLinearMap ↔ realize m (B (wrap hu)) ∈ E := by
  rw [Submodule.mem_comap,ContinuousLinearMap.coe_coe,pull_eq h hu v he]
  exact realize_mem_lifted hm _

theorem conv_preimage {Γ : Set Spatial.Plane} (dom : Domain D Γ) (hu : Supported D u) :
    ∃ v : X D, ⇑(curl D v) =ᵐ[volume.restrict D] conv u := by
  obtain ⟨q,hq⟩ := conv_rep hu
  obtain ⟨v,hv⟩ := dom.curl_bijective.2 q.val
  refine ⟨v,?_⟩
  rw [hv,← hq]
  exact (representative_represents q).2.2.2.symm

theorem convection_iff (hm : m ≤ 1) (hr : 0 < r) (hs : 2*r < 1) :
    Convections E (disk z r) ↔
      LocalConvections ((lifted E hm).comap (pull (flat z hr hs)).toLinearMap) (disk z r) := by
  rw [wrapped_iff hr hs]
  have dom := auxiliary_domain z hr
  constructor
  · intro h u hd hc hi hs'
    have hu : Supported (disk z r) u := ⟨hd,hc,hi,hs'⟩
    obtain ⟨v,hv⟩ := conv_preimage dom hu
    exact ⟨v,(mem_conv_iff _ hm hu v hv).mpr (h u hu),hv⟩
  intro h u hu
  obtain ⟨v,hv,he⟩ := h u hu.smooth hu.compact hu.inside hu.sol
  exact (mem_conv_iff _ hm hu v he).mp hv

end SingleControl.TorusStress
