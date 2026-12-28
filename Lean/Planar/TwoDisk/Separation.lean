module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Advection

/-! # Stability of support separation on a nonempty interval of shifts -/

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

/-- A single disjoint position, as in Corollary 4.5. -/
def Separates (v : Plane → Plane) (q : ℂ) : Prop :=
  ∃ α : ℂ, ‖α‖ = 1 ∧ Disjoint (tsupport v) (tsupport (rotate q α v))

theorem Separates.smul (h : Separates v q) (a : ℝ) : Separates (a • v) q := by
  obtain ⟨α,ha,hd⟩ := h
  refine ⟨α,ha,?_⟩
  rw [rotate_smul]
  have hs (w : Plane → Plane) : tsupport (a • w) ⊆ tsupport w := by
    apply closure_mono
    exact fun _ hx h' => hx (by rw [Pi.smul_apply,h',smul_zero])
  exact hd.mono (hs _) (hs _)

theorem Separates.neg (h : Separates v q) : Separates (-v) q := by simpa using h.smul (-1)

theorem shift_parameter (h : ‖β‖ = 1) :
    ∃ s ∈ Icc 0 (2*π), phase (-s) = β := by
  have h₁ := Complex.arg_le_pi β
  have h₂ := Complex.neg_pi_lt_arg β
  have hp := Real.pi_pos
  by_cases h' : β.arg ≤ 0
  · exact ⟨-β.arg,⟨by linarith,by linarith⟩,by rw [neg_neg,phase_arg h]⟩
  · refine ⟨2*π-β.arg,⟨by linarith,by linarith⟩,?_⟩
    have he := periodic_phase (-(2*π-β.arg))
    rwa [show -(2*π-β.arg)+2*π = β.arg by ring,phase_arg h,eq_comm] at he

theorem rotate_support_iff (h : ‖α‖ = 1) :
    x ∈ tsupport (rotate q α v) ↔ pivot q (conj α) x ∈ tsupport v := by
  refine ⟨rotate_support,fun hx => ?_⟩
  have he : v = rotate q (conj α) (rotate q α v) := by
    rw [rotate_mul,mul_comm,unit_star h,rotate_one]
  nth_rw 1 [he] at hx
  have h' := rotate_support hx
  rwa [starRingEnd_self_apply,pivot_inverse' h] at h'

theorem open_separation (hv : HasCompactSupport v)
    (hd : Disjoint (tsupport v) (tsupport (rotate q (phase (-s)) v))) :
    ∀ᶠ b in 𝓝 s, Disjoint (tsupport v) (tsupport (rotate q (phase (-b)) v)) := by
  have he (b : ℝ) (x : Plane) :
      x ∈ tsupport (rotate q (phase (-b)) v) ↔ pivot q (phase b) x ∈ tsupport v := by
    rw [rotate_support_iff (phase_norm _),phase_neg,starRingEnd_self_apply]
  let N := (fun w : ℝ × Plane => pivot q (phase w.1) w.2) ⁻¹' (tsupport v)ᶜ
  have ho : IsOpen N := (isClosed_tsupport v).isOpen_compl.preimage (pivot_phase_smooth q).continuous
  have hi : ({s} : Set ℝ) ×ˢ tsupport v ⊆ N := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    obtain rfl : b = s := hb
    exact fun h => Set.disjoint_left.mp hd hx ((he _ _).mpr h)
  obtain ⟨U,W,hU,_,hs,hW,h⟩ := generalized_tube_lemma isCompact_singleton hv ho hi
  filter_upwards [hU.eventually_mem (hs (mem_singleton s))] with b hb
  exact Set.disjoint_left.mpr fun x hx hx' => h (show (b,x) ∈ U ×ˢ W from ⟨hb,hW hx⟩) ((he b x).mp hx')

theorem Separates.interval (h : Separates v q) (hv : HasCompactSupport v) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo 0 (2*π) ∧
      ∀ s ∈ Ioo a b, Disjoint (tsupport v) (tsupport (rotate q (phase (-s)) v)) := by
  obtain ⟨β,hβ,hd⟩ := h
  obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := shift_parameter hβ
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (open_separation hv hd)
  have hp := Real.pi_pos
  refine ⟨max 0 (s-δ),min (2*π) (s+δ),?_,?_,?_⟩
  · simp only [max_lt_iff,lt_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro x hx
    exact ⟨(max_lt_iff.mp hx.1).1,(lt_min_iff.mp hx.2).1⟩
  · intro x hx
    apply he
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [(max_lt_iff.mp hx.1).2],by linarith [(lt_min_iff.mp hx.2).2]⟩

theorem shifted_steady (hv : ContDiff ℝ ∞ v) (h : Steady v)
    (hd : Disjoint (tsupport v) (tsupport (rotate q (phase (-s)) v))) (t : ℝ) :
    Steady (rotate q (phase (t-s)) v - rotate q (phase t) v) := by
  refine (h.rotate hv (phase_norm _) _).sub (h.rotate hv (phase_norm _) _) ?_
  rw [phase_sub,← rotate_mul]
  exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hd (rotate_support hy)
    (rotate_support hx)

end Planar.Interior.TwoDisk
