module
public import SingleControl.CalibrationSubsequence
public import SingleControl.PulsePrefixJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The normalized packet limit for all square-integrable curls -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {B M K A₀ θ h r R : ℝ} {ψ : ℝ → ℝ} {z : Scalar (interior A)} {w : Wall L}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}

variable {c : Arcs (interior A) Γ} {y : Cone.Rough.BoundaryData c} {σ : ℝ}

theorem normalized_le {Ω : Set Plane} (dom : Domain Ω Γ)
    {z : Scalar Ω} {N : ℝ} (hp : PhysicalBounds dom (θ^6*(A₀*h)) N z)
    (hh : 0 < h) (v w : Scalar Ω) :
    |normalized dom z h v-normalized dom z h w| ≤
      (N*θ^6*A₀*√(volume.real Ω))*‖v-w‖ := by
  rw [normalized,normalized,← sub_div,← inner_sub_right,← map_sub,abs_div,abs_of_pos hh,
    div_le_iff₀ hh]
  exact (hp.dual _).trans_eq (by ring)

theorem normalized_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : SingleControl.Inlet.Trace c ψ)
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (hθ : 0 < θ)
    {ι : Type*} {l : Filter ι} {h : ι → ℝ} {z : ι → Scalar (interior A)}
    {w : ι → Wall L} {e : Wall L}
    (hh : Tendsto h l (𝓝[>] 0))
    (hd : ∀ᶠ i in l, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) (w i))
    (hw : ∀ v, Tendsto (fun i => wallLoad tube dom (w i) v) l (𝓝 (wallLoad tube dom e v)))
    (v : Scalar (interior A)) :
    Tendsto (fun i => normalized dom (z i) (h i) v) l
      (𝓝 (functional dom y v + wallLoad tube dom e v)) := by
  obtain ⟨N,_,hn⟩ := delivered_bounds tube dom hB hθ hA M
  let F := functional dom y + wallLoad tube dom e
  let G := fun (i : ι) (a : Scalar (interior A)) => normalized dom (z i) (h i) a - F a
  have he : ∀ᶠ i in l, ∀ a b, |G i a-G i b| ≤
      (N*θ^6*A₀*√(volume.real (interior A)) + ‖F‖)*‖a-b‖ := by
    filter_upwards [hd,hh.eventually hn,hh.eventually self_mem_nhdsWithin] with i di hi hi'
    intro a b
    unfold G
    rw [sub_sub_sub_comm,← map_sub,add_mul]
    refine (abs_sub _ _).trans (add_le_add (normalized_le dom (hi di) hi' _ _) ?_)
    rw [← Real.norm_eq_abs]
    exact F.le_opNorm _
  have hv (a : TestSpace (interior A)) : Tendsto (fun i => G i a) l (𝓝 0) := by
    obtain ⟨C,_,hc⟩ := tested_strength tube dom align hψ hy hB hr hR hA M K a
    have ha : Tendsto (fun i => normalized dom (z i) (h i) a -
        (functional dom y a + wallLoad tube dom (w i) a)) l (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (show Tendsto (fun i => C*h i) l (𝓝 0) from by
          simpa using (tendsto_nhdsWithin_iff.mp hh).1.const_mul C)
      filter_upwards [hd] with i hi
      rw [Real.norm_eq_abs]
      exact hc hi
    have h₁ := ha.add ((hw a).const_add (functional dom y a))
    have h₂ : Tendsto (fun i => normalized dom (z i) (h i) a) l (𝓝 (F a)) := by
      simpa only [sub_add_cancel,zero_add] using! h₁
    simpa only [G,sub_self] using h₂.sub_const (F a)
  simpa only [G,sub_add_cancel,zero_add] using!
    (test_dense_limit dom.isOpen he hv v).add_const (F v)

theorem normalized_subsequence (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : SingleControl.Inlet.Trace c ψ)
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (hθ : 0 < θ)
    {h : ℕ → ℝ} {z : ℕ → Scalar (interior A)}
    (hh : Tendsto h atTop (𝓝[>] 0))
    (hd : ∀ᶠ i in atTop, ∃ w, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) w) :
    ∃ (e : Wall L) (p : ℕ → ℕ), StrictMono p ∧
      ‖e‖ ≤ correctionConstant A₀ M B K r R * θ * √L ∧
      ∀ v, Tendsto (fun i => normalized dom (z (p i)) (h (p i)) v) atTop
        (𝓝 (functional dom y v + wallLoad tube dom e v)) := by
  classical
  let Q := fun i => Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i)
  let w := fun i => if h : ∃ w, Q i w then h.choose else 0
  have hw : ∀ᶠ i in atTop, Q i (w i) := by
    filter_upwards [hd] with i hi
    change ∃ w, Q i w at hi
    simpa only [w,dite_eq_left hi] using hi.choose_spec
  obtain ⟨e,p,hp,he,hq⟩ := load_subsequence tube dom w
    (hw.mono fun _ hi => Delivered.bound hi)
  exact ⟨e,p,hp,he,normalized_limit tube dom align hψ hy hB hr hR hA hθ
    (hh.comp hp.tendsto_atTop) (hp.tendsto_atTop.eventually hw) hq⟩

end SingleControl.Calibration
