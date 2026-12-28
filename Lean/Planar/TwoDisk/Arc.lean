module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Turns

/-! # A continuous arc of admissible middle centres -/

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

/-- Centres reached by moving the original pair, with both moved disks
disjoint from the original middle disk. -/
def allowed (m n : ℂ) (b : ℝ) : Set ℂ :=
  {d | ∃ α : ℂ, ‖α‖ = 1 ∧ α*m = d ∧ 2*b < ‖d-m‖ ∧ 2*b < ‖α*n-m‖}

theorem unit_sq (h : ‖α‖ = 1) : α.re^2 + α.im^2 = 1 := by
  rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]

theorem chord_mono (h : ‖α‖ = 1) (h' : ‖β‖ = 1) (hr : β.re ≤ α.re) :
    ‖α-1‖ ≤ ‖β-1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  nlinarith [unit_sq h,unit_sq h']

def abscissa (α : ℂ) (t : ℝ) := (1-t)*α.re-t

/-- The semicircle from `α` to `-1` in the half-plane of `α`. -/
def arc (α : ℂ) (t : ℝ) : ℂ :=
  ⟨abscissa α t, if 0 ≤ α.im then √(1-abscissa α t ^ 2) else -√(1-abscissa α t ^ 2)⟩

theorem arc_continuous (α : ℂ) : Continuous (arc α) := by
  have hc : Continuous (abscissa α) := (continuous_const.sub continuous_id).mul
    continuous_const |>.sub continuous_id
  have hs : Continuous (fun t => √(1-abscissa α t ^ 2)) :=
    (continuous_const.sub (hc.pow 2)).sqrt
  change Continuous (fun t => ℭ (abscissa α t,
    if 0 ≤ α.im then √(1-abscissa α t ^ 2) else -√(1-abscissa α t ^ 2)))
  by_cases h : 0 ≤ α.im
  · simp only [ite_eq_left h]
    exact (ℭ).continuous.comp (hc.prodMk hs)
  · simp only [ite_eq_right h]
    exact (ℭ).continuous.comp (hc.prodMk hs.neg)

theorem arc_zero (h : ‖α‖ = 1) : arc α 0 = α := by
  apply Complex.ext
  · simp [arc,abscissa]
  · simp only [arc,abscissa,sub_zero,one_mul,
      show 1 - α.re ^ 2 = α.im ^ 2 by linarith [unit_sq h],Real.sqrt_sq_eq_abs]
    split
    · exact abs_of_nonneg ‹_›
    · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_neg]

theorem arc_one (α : ℂ) : arc α 1 = -1 := by
  apply Complex.ext <;> simp [arc,abscissa]

theorem arc_properties (h : ‖α‖ = 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖arc α t‖ = 1 ∧ (arc α t).re ≤ α.re ∧ 0 ≤ (arc α t).im * α.im := by
  have hr := (Complex.abs_re_le_norm α).trans h.le
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have h₁ : -1 ≤ abscissa α t := by unfold abscissa; nlinarith [ht.2]
  have h₂ : abscissa α t ≤ α.re := by unfold abscissa; nlinarith [ht.1]
  have hs : 0 ≤ 1-abscissa α t ^ 2 := by nlinarith
  refine ⟨?_,h₂,?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
    simp only [arc]
    split <;> nlinarith [Real.sq_sqrt hs]
  · simp only [arc]
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) ‹_›
    · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (le_of_not_ge ‹_›)

theorem arc_other (h : ‖α‖ = 1) (h' : ‖β‖ = 1) (hi : 0 ≤ β.im*α.im) :
    ‖α-1‖ ≤ ‖β*α-1‖ ∨ ‖α+1‖ ≤ ‖β*α-1‖ := by
  have hm : ‖β*α‖ = 1 := by rw [norm_mul,h,h',one_mul]
  obtain ⟨hl,hu⟩ := abs_le.mp ((Complex.abs_re_le_norm β).trans h'.le)
  rcases le_total 0 α.re with hp|hp
  · left
    apply chord_mono h hm
    rw [Complex.mul_re]
    nlinarith
  · right
    have hn : ‖-α‖ = 1 := by rw [norm_neg,h]
    have hb : (β*α).re ≤ (-α).re := by rw [Complex.mul_re,Complex.neg_re]; nlinarith
    have hd := chord_mono hn hm hb
    rwa [show -α-1 = -(α+1) by ring,norm_neg] at hd

theorem equal_radii (hb : 0 < b) (he : ‖n‖ = ‖m‖) (hs : 2*b < ‖n-m‖) :
    b < ‖m‖ ∧ ∃ α : ℂ, ‖α‖ = 1 ∧ α*m = n := by
  have h : b < ‖m‖ := by linarith [norm_sub_le n m]
  have hm := hb.trans h
  exact ⟨h,n/m,by rw [norm_div,he,div_self hm.ne'],div_mul_cancel₀ n (norm_pos_iff.mp hm)⟩

theorem arc_allowed (h : ‖α‖ = 1) (he : α*m = n) (hs : 2*b < ‖n-m‖)
    (hp : 2*b < ‖n+m‖) (ht : t ∈ Icc (0 : ℝ) 1) :
    arc α t * m ∈ allowed m n b := by
  obtain ⟨hβ,hl,hi⟩ := arc_properties h ht
  have hm {a c : ℂ} (h' : ‖a‖ ≤ ‖c‖) : ‖a*m‖ ≤ ‖c*m‖ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right h' (norm_nonneg _)
  refine ⟨arc α t,hβ,rfl,?_,?_⟩
  · have h₁ := hm (chord_mono h hβ hl)
    rw [sub_mul,sub_mul,one_mul,he] at h₁
    exact hs.trans_le h₁
  · rcases arc_other h hβ hi with h₁|h₁
    · have h₂ := hm h₁
      rw [sub_mul,sub_mul,one_mul,mul_assoc,he] at h₂
      exact hs.trans_le h₂
    · have h₂ := hm h₁
      rw [add_mul,sub_mul,one_mul,mul_assoc,he] at h₂
      exact hp.trans_le h₂

/-- The semicircle leads to an entire disk of translations. -/
theorem reach_disk (hρ : 0 < ρ) (hb : 8*ρ ≤ b) (he : ‖n‖ = ‖m‖)
    (hs : 2*b < ‖n-m‖) (hp : 2*b < ‖n+m‖) :
    ∃ z₀ : ℂ, ‖z₀-n‖ = 7*ρ ∧ ∀ z : ℂ, ‖z-z₀‖ < 3*ρ →
      Rotations.Reach (allowed m n b) n ρ z := by
  obtain ⟨_,α,hα,hα'⟩ := equal_radii (by linarith : 0 < b) he hs
  refine Rotations.coverage (γ := fun t => arc α t * m) hρ
    ((arc_continuous α).mul continuous_const) (fun _ => arc_allowed hα hα' hs hp) ?_ ?_
  · rw [arc_zero hα,hα']
  · rw [arc_one,neg_one_mul,show -m-n = -(n+m) by ring,norm_neg]
    linarith

end Planar.Interior.TwoDisk
