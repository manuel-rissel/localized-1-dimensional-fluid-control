module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Differences
public import Planar.TwoDisk.Interactions
public import Planar.DiskControl.Control

/-! # The two-disk criterion and its physical consequence on bounded domains -/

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

variable {m n : ℂ} {A M C : Plane → Plane}
variable {κ η : ℝ}

open WallEvolution
local notation "μ" => volume.restrict Ω

theorem Setup.mono (h : Setup O m n b R L κ η A M C) (hi : O ⊆ B) :
    Setup B m n b R L κ η A M C :=
  {h with inside := h.inside.trans hi, outer := h.outer.mono hi}

/-- Rescaling by any three nonzero coefficients preserves all geometric,
support and steady-flow conditions. -/
theorem Setup.scale (h : Setup O m n b R L κ η A M C) {s₁ s₂ s₃ : ℝ}
    (hs : s₁*s₂*s₃ ≠ 0) :
    Setup O m n b R L (s₁*κ) (s₂*η) (s₁ • A) (s₂ • M) (s₃ • C) := by
  obtain ⟨h₁₂,h₃⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₁₂
  exact ⟨h.geo,h.inside,h.outer.smul _,h.middle.smul _,h.small.smul _,h.first.smul _,
    h.second.smul _,h.third.smul _,h.rigid.smul _,h.rigidM.smul _,mul_ne_zero h₁ h.rate,
    mul_ne_zero h₂ h.rateM,smul_ne_zero h₃ h.nonzero⟩

theorem Setup.local_wall {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}
    (h : Setup Ω m n b R L κ η A M C)
    (hc : IsClosed (E : Set (X Ω))) (hr : Returns.Stable (rule dom) E)
    (hw : A+M+C ∈ wall E) :
    ∃ z r, 0 < r ∧ closure (disk z r) ⊆ Ω ∧ LocalConvections E (disk z r) := by
  obtain ⟨z,hz,hd,ht⟩ := h.seed_translation_differences (wall_rotates hc hr) hw
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  obtain ⟨r,hr',hb,hs⟩ := shrink hρ h.small.compact h.small.inside
  have hD := hz.trans h.inside
  have hB : disk (χ n) r ⊆ Ω :=
    (subdisk_same hr' (show r ≤ b by linarith [h.geo.bound])).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)
  have hC : Supported (disk (χ n) r) C := { h.small with inside := hs }
  exact ⟨z,R/8-r,sub_pos.mpr hb,
    (closure_disk_small (sub_pos.mpr hb) (by linarith)).trans hD,
    local_of_differences hc (interacts hc hr) hr' hb hB hD hC h.nonzero h.third hd ht⟩

theorem single_observes (dom : Domain Ω Γ) {w : X Ω} (hw : curl Ω w ∈ TestSpace Ω)
    (hs : LocallySaturating dom {w}) : Observes (val Ω w) := by
  intro ν T Δ hν hd ht x hx F hf k L v ε hε
  let W : Unit → X Ω := fun _ => w
  have hW : LocallySaturating dom (range W) := by
    rwa [show range W = {w} from range_const]
  obtain ⟨α,hα,h⟩ := interior_family dom (fun _ => hw) hW hν hd ht x hx F hf L v hε
  refine ⟨α (),hα (),?_⟩
  have he : Multiple.drive F W α = load F (val Ω w) (α ()) := by
    funext t
    simp [Multiple.drive,W,load]
  rw [he] at h
  exact h

/-- The R/8 special case of Theorem 5.3 on a bounded domain, including
scalar control in the final interval with exact observations. -/
theorem bounded_two_disk_control (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : Setup O m n b R L κ η A M C) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ (A+M+C) ∧
      LocallySaturating dom {w} ∧ Observes (val Ω w) := by
  have H := h.mono hi
  obtain ⟨w,he,hc⟩ := H.whole.jet dom
  have hw : A+M+C ∈ wall (generated dom {w}) :=
    ⟨w,Returns.contains (rule dom) {w} (mem_singleton w),he⟩
  have hs : LocallySaturating dom {w} := H.local_wall
    (Returns.closed (rule dom) {w}) (Returns.stable (rule dom) {w}) hw
  refine ⟨w,he,hs,single_observes dom ?_ hs⟩
  have hi' := (planarCurl_tsupport_subset _).trans H.whole.inside
  exact ⟨planarCurl (A+M+C),planarCurl_contDiff H.whole.smooth,compact_of_inside dom hi',hi',hc.symm⟩

/-- Remark 5.4 for this R/8 configuration on a bounded domain. -/
theorem bounded_weighted_control (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : Setup O m n b R L κ η A M C) {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ (s₁ • A+s₂ • M+s₃ • C) ∧
      LocallySaturating dom {w} ∧ Observes (val Ω w) :=
  bounded_two_disk_control dom hi (h.scale hs)

end Planar.Interior.TwoDisk
