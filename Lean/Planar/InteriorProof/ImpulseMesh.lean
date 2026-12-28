module

public import Planar.InteriorProof.ShortSteps

/-! # Replacing an available constant drive by finitely many impulses -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] {ν b s t T h a c : ℝ}
    {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}

structure Curve (Ω : Set Plane) (K : Type) [MetricSpace K] where
  q : ℝ × K → Data Ω
  r : ℝ × K → Scalar Ω
  cont : Continuous q
  slope : Continuous r
  deriv : ∀ t k, HasDerivAt (fun u => (q (u,k)).1) (r (t,k)) t

def Curve.state (p : Curve Ω K) (dom : Domain Ω Γ) (t : ℝ) : C(K,X Ω) :=
  ⟨fun k => reconstruction dom.curl_bijective (p.q (t,k)).1,
    (reconstruction dom.curl_bijective).continuous.comp
      ((p.cont.comp (continuous_const.prodMk continuous_id)).fst)⟩

@[simp] theorem Curve.curl_state (p : Curve Ω K) (dom : Domain Ω Γ) (t : ℝ) (k : K) :
    curl Ω (p.state dom t k) = (p.q (t,k)).1 := curl_reconstruction _ _

/-- During one free step subtract the accumulated auxiliary forcing.
A jump restores precisely this amount at the right endpoint. -/
def Curve.coast (p : Curve Ω K) (D : Data Ω) (s u : ℝ) (k : K) : Data Ω :=
  p.q (s+u,k) - u • D

theorem Curve.coast_deriv (p : Curve Ω K) (D : Data Ω) (s u : ℝ) (k : K) :
    HasDerivAt (fun v => (p.coast D s v k).1) (p.r (s+u,k) - D.1) u := by
  have h := (p.deriv (s+u) k).comp_const_add s u
  have hd := (hasDerivAt_id' u).smul_const D.1
  rw [one_smul] at hd
  exact h.sub hd

set_option synthInstance.maxHeartbeats 100000 in
theorem Curve.step (p : Curve Ω K) {D : Data Ω} (hD : D ∈ valid dom)
    (hjump : reconstruction dom.curl_bijective D.1 ∈ E)
    (hν : 0 < ν) (hh : 0 < h) (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (hsmall : (t-s)*(a/h) ≤ 1/2)
    (hv : ∀ u ∈ Icc s t, ∀ k, p.q (u,k) ∈ valid dom)
    (hA : ∀ u ∈ Icc 0 (t-s), ∀ k, 2 * ‖h • (p.coast D s u k).2.2.1‖ + 1 ≤ a)
    (hB : ∀ u ∈ Icc 0 (t-s), ∀ k, ‖h • (drift ν (p.coast D s u k) - (p.r (s+u,k) - D.1))‖ ≤ c) :
    Schedule ν F E s (p.state dom s) t (p.state dom t) (exponent a h s t) (cost ν h c F s t) := by
  let A := ContinuousMap.const K (t-s)
  let z := reconstruction dom.curl_bijective D.1
  let M := p.state dom t - A • ContinuousMap.const K z
  have hM (k : K) : curl Ω (M k) = (p.coast D s (t-s) k).1 := by
    change curl Ω (p.state dom t k - (t-s) • z) = _
    rw [map_sub,map_smul,curl_state,show curl Ω z = _ from curl_reconstruction _ _,
      coast,add_sub_cancel]
    rfl
  have h₀ : 0 < t-s := sub_pos.mpr hst
  have hf' := shift_force hs hst.le ht hf
  have hcst := cost_nonneg hν hh hst.le c F
  have he : 0 ≤ exponent a h s t := by unfold exponent; positivity
  have hfree : Schedule ν F E s (p.state dom s) t M (exponent a h s t) (cost ν h c F s t) := by
    rw [← zero_add (exponent a h s t),← zero_add (cost ν h c F s t)]
    refine (Schedule.start _ _).free hst he hcst ?_
    intro k u v hadv
    obtain ⟨sol,hend⟩ := hadv
    have hcont : Continuous (fun τ => p.coast D s τ k) :=
      (p.cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).sub
        (continuous_id.smul continuous_const)
    have hd : Continuous (fun τ => p.r (s+τ,k) - D.1) :=
      (p.slope.comp ((continuous_const.add continuous_id).prodMk continuous_const)).sub continuous_const
    have hval (τ) (hτ : τ ∈ Icc 0 (t-s)) : p.coast D s τ k ∈ valid dom :=
      (valid dom).sub_mem (hv _ ⟨le_add_of_nonneg_right hτ.1,by linarith [hτ.2]⟩ k)
        ((valid dom).smul_mem _ hD)
    have hwork : (∫ r in (0:ℝ)..(t-s), ‖F (s+r)‖^2) = (∫ r in s..t, ‖F r‖^2) := by
      rw [intervalIntegral.integral_comp_add_left (fun r => ‖F r‖^2) s,
        add_zero,add_sub_cancel]
    have hcomp := free_leg dom hν hh h₀ hf' ha hsmall hcont hd
      (fun τ => p.coast_deriv D s τ k) hval (fun τ hτ => hA τ hτ k)
      (fun τ hτ => hB τ hτ k) sol hend
    rw [hwork, show p.coast D s 0 k = p.q (s,k) by rw [coast,add_zero,zero_smul ℝ D,sub_zero]] at hcomp
    rw [hM,curl_state]
    exact hcomp
  have hadd := hfree.jump hjump A
  simpa only [M,z,sub_add_cancel] using hadd

end Planar.Interior.Passage
