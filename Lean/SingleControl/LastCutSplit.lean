module
public import SingleControl.LastCutCoast

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cut and final free evolution in a single effective trajectory -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


open SingleControl.Reset
variable {f : Drive Ω b} {P : Set (Data Ω b)} {x₀ : Solenoidal Ω}
    {l : VelocityInterpolation Ω K} {u : V Ω b} {U : ℝ → H Ω}

variable {Q : Set (Scalar Ω)} {D : Set (Drive Ω b)} {ρ θ : ℝ}
    {m : OutwardLift p Y} {dom : Domain Ω Γ}


open SingleControl.Injection
variable {a : ℝ}

theorem cut_prefix (dom : Domain Ω Γ) (hY : ProfileLift p Y) (ha : a ≤ b)
    (h : Solution l ν x₀.val (fun t => signal L a δ t • Y) f 0 u U) :
    ∃ v, Solution l ν x₀.val (fun t => signal L a δ t • Y) (initialDrive ha f) 0 v U := by
  have hi : U 0 = x₀.val := by
    obtain ⟨_,_,_,_,hw⟩ := h.2
    exact Path.initial hw
  have he : 0 + a ≤ b := by rwa [zero_add]
  have hf : ⇑(initialDrive ha f) =ᵐ[time a] fun t => f (0+t) := by
    simpa only [zero_add] using initialDrive_ae ha f
  have hg : ⇑(0 : Lp (H1 Ω) 2 (time a)) =ᵐ[time a]
      fun t => (0 : Lp (H1 Ω) 2 (time b)) (0+t) := by
    filter_upwards [Lp.coeFn_zero (H1 Ω) 2 (time a),
      Cone.Rough.shift_ae le_rfl he (Lp.coeFn_zero (H1 Ω) 2 (time b))] with t h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨M,_,hz⟩ := hY.velocity dom (signal_smooth L a δ).continuous a
  obtain ⟨v,_,hv⟩ := h.shift dom.isOpen le_rfl he hz
    (Eventually.of_forall fun t => by simp only [zero_add]) hf hg
  exact ⟨v,by simpa only [hi,zero_add] using hv⟩

theorem cut_coast (dom : Domain Ω Γ) (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a < b)
    (h : Solution l ν x₀.val (fun t => signal L a δ t • Y) f 0 u U)
    {z : Scalar Ω} (hz : U a = curlVelocity dom z) :
    ∃ q, U b = curlVelocity dom q ∧
      Gap ν (b-a) (fun t => f (a+t)) (recover dom z) q := by
  have h₀ : ∀ᵐ t ∂volume.restrict (Icc a b), signal L a δ t • Y = 0 := by
    have hi := interior_maximal ((subset_tsupport _).trans (signal_support L a hδ))
      (signal_smooth _ _ _).continuous.isOpen_support
    rw [interior_Icc] at hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have he : signal L a δ t = 0 := Function.notMem_support.mp fun hn => (hi hn).2.not_ge ht.1
    rw [he,zero_smul]
  have h₁ : ∀ᵐ t ∂volume.restrict (Icc a b), (0 : Lp (H1 Ω) 2 (time b)) t = 0 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha) (Lp.coeFn_zero _ _ _)
  have hu := (h.smoothing dom hν ha hab.le le_rfl h₀ h₁).1 b (right_mem_Ioc.mpr hab)
  have hr := h.restart ha hab.le le_rfl h₀ h₁
  rw [hz] at hr
  obtain ⟨r,hr,_⟩ := hr
  refine ⟨curl Ω (strongValue Ω (U b)),?_,r,_,?_,rfl⟩
  · change U b = val Ω (reconstruction dom.curl_bijective _)
    rw [reconstruction_curl,hu]
  simp only [hr,add_sub_cancel]
  exact hu

theorem gap_prefix (p : Data Ω b) (ha : a ≤ b) (q : Scalar Ω) :
    Gap ν a (⇑(initialDrive ha p.2)) p.1 q → Gap ν a (⇑p.2) p.1 q := by
  rintro ⟨u,y,hy,hq⟩
  obtain ⟨v,hv⟩ := energy_force u (initialDrive_ae ha p.2)
  exact ⟨v,y,by rw [hv]; exact hy,hq⟩

end SingleControl.Cut
