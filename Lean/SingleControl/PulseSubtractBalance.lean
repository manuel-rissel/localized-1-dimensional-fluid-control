module

public import SingleControl.PulseSubtractTest
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restoring the jump terms in velocity coordinates
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C t : ℝ} {s : Slot} {dom : Domain Ω Γ}
  {W P : ℝ → Scalar Ω} {R A : ℝ → H Ω}

variable {Q : ι → ℝ → Scalar Ω} {L R₀ : ι → ℝ → H Ω}

theorem gradient_graph (dom : Domain Ω Γ) (z : X Ω) :
    DirichletGraph (potentialMap dom (curl Ω z)) (testGradient z) := by
  obtain ⟨g,hw,hg⟩ := potential_weak dom (curl Ω z)
  have he : turnField Ω g = turnField Ω (testGradient z) := by
    rw [← hg,turned]
    change val Ω (reconstruction dom.curl_bijective (curl Ω z)) = _
    rw [reconstruction_curl]
  have hi : g = testGradient z := by
    apply ext_inner_right ℝ
    intro v
    rw [← turnField_inner,he,turnField_inner]
  exact hi ▸ hw.graph

theorem removed_law (dom : Domain Ω Γ) (hp : Packed T Δ p)
    (hs : ∀ i, PassiveFlux (p i) (Q i) (L i))
    (hw : WeakFlux T W A) (ha : MemLp A 2 (time T))
    (hr : SquareField p R₀)
    (old : ι → Scalar Ω) (z : X Ω) {b : ℝ → ℝ} (hb : Integrable b (time T))
    (he : ∀ᵐ r ∂time T, -⟪A r - pulseField p L r,testGradient z⟫_ℝ =
      b r - ⟪pulseField p R₀ r,testGradient z⟫_ℝ) :
    CoefficientLaw T (fun t => ⟪recover dom (remainder p Q W t),val Ω z⟫_ℝ) b p R₀
      (testGradient z) (jumpPair dom old old (fun i => Q i (p i).stop) (curl Ω z)) := by
  intro t ht
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hi := ((hr.mem T).mono_measure hm).integrable (by norm_num)
  have hf := integral_congr_ae (ae_mono hm he)
  rw [integral_neg,integral_sub (hb.mono_measure hm) (Integrable.inner_const hi _),
    hr.integral] at hf
  have h := subtraction hp hs hw ha (gradient_graph dom z) ht
  have hz : recover dom (curl Ω z) = val Ω z := by
    change val Ω (reconstruction dom.curl_bijective (curl Ω z)) = _
    rw [reconstruction_curl]
  have hj i : jumpPair dom old old (fun i => Q i (p i).stop) (curl Ω z) i =
      -⟪potentialMap dom (curl Ω z),Q i (p i).stop⟫_ℝ := by
    rw [jumpPair,map_add,add_sub_cancel_left,potential_pairing,neg_neg,real_inner_comm]
  have hu w : ⟪recover dom w,val Ω z⟫_ℝ = -⟪potentialMap dom (curl Ω z),w⟫_ℝ := by
    rw [potential_pairing,hz,neg_neg,real_inner_comm]
  simp only [hu,hj,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  have hn (P : Prop) [Decidable P] (v : ℝ) : (if P then -v else 0) = -(if P then v else 0) := by
    split <;> simp
  simp_rw [hn,Finset.sum_neg_distrib]
  rw [h,neg_add,neg_add,hf]
  abel

end SingleControl.Pulse.Cartesian
