module
public import SingleControl.IdealEndpointFinish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single plan for the reset, injection, rearrangement and free regularization -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {dom : Domain Ω Γ}


def curlTolerance (dom : Domain Ω Γ) (ε : ℝ) :=
  ε/(‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖+1)

theorem curlTolerance_pos (dom : Domain Ω Γ) (he : 0 < ε) : 0 < curlTolerance dom ε := by
  unfold curlTolerance
  positivity

theorem curlTolerance_bound (dom : Domain Ω Γ)
    (h : ‖x-q‖ < curlTolerance dom ε) :
    ‖reconstruction dom.curl_bijective x - reconstruction dom.curl_bijective q‖ < ε := by
  let K := (reconstruction dom.curl_bijective).toContinuousLinearMap
  rw [← map_sub]
  apply (K.le_opNorm _).trans_lt
  have hc : 0 < ‖K‖+1 := by positivity
  have hm : (‖K‖+1)*curlTolerance dom ε = ε := mul_div_cancel₀ _ hc.ne'
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg (x-q))).trans_lt ((mul_lt_mul_of_pos_left h hc).trans_eq hm)

/-- The same plan works for all data and targets. The error margin ζ
is split between the auxiliary endpoint and realization of the spatial map. -/
structure Plan (dom : Domain Ω Γ) (ψ : Plane → ℝ)
    (P : Set (Data Ω T)) (W : Set E) (L : E →ₗ[ℝ] Scalar Ω) (a η ε : ℝ) where
  accuracy : 0 < ε
  b : ℝ
  time : b ∈ Ioo a T
  ζ : ℝ
  margin : ζ ∈ Ioo 0 (T-b)
  r : ℝ
  aux : Auxiliary dom ψ P W L a b η (ζ/2) r
  finish : ∀ p ∈ P, ∀ y ∈ W, Finishes dom b ζ (curlTolerance dom ε) (L y) p.2

theorem plan (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0)
    (ha : 0 < a) (hat : a < T) (hc : IsCompact P) (hL : Regular L) (hW : IsCompact W)
    (hη : 0 < η) (he : 0 < ε) : Nonempty (Plan dom ψ P W L a η ε) := by
  obtain ⟨b,hb,ζ,hζ,ht⟩ := terminal_delay dom ha.le hat (hW.image L.continuous_of_finiteDimensional)
    (hc.image continuous_snd) (curlTolerance_pos dom he)
  obtain ⟨r,⟨u⟩⟩ := (prepare_injection dom hψ hn hm ha (Ioo_subset_Ioc_self hb) hc hL hW
    hη (half_pos hζ.1)).exists
  exact ⟨he,b,hb,ζ,hζ,r,u,fun p hp y hy =>
    ht _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hp)⟩

end SingleControl.Injection
