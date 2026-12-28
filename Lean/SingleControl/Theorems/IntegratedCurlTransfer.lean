module
public import SingleControl.Theorems.IntegratedCurlGradient
import Mathlib.Tactic.Positivity

/-! # Returning to the physical time interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

variable {d : ℝ} {J J' : ℝ → H Ω} {w w' : H Ω}
  {r : EnergyVelocity Ω ν d w J} {r' : EnergyVelocity Ω μ d w' J'}

/-- The continuous velocity has its actual strong representative at every
observation time, and the curl agrees with the restarted path. -/
theorem strong_observation (hs : s ≤ b) (hd : d = T-s)
    (hu : ∀ t, r.U t = u.U (s+t)) (P : CurlPath r) (ht : t ∈ Icc b T) :
    val Ω (strongValue Ω (u.U t)) = u.U t ∧
    curl Ω (strongValue Ω (u.U t)) = P.z (t-s) := by
  have ht' : t-s ∈ Icc 0 d :=
    ⟨sub_nonneg.mpr (hs.trans ht.1),(sub_le_sub_right ht.2 _).trans hd.ge⟩
  have he : r.U (t-s) = u.U t := by rw [hu,add_sub_cancel]
  have hv := val_strongValue (P.strong _ ht')
  rw [he] at hv
  exact ⟨hv,P.value _ ht' _ (hv.trans he.symm)⟩

/-- The physical H¹ supremum and the full integral of the squared
gradient difference have a common bound. The choice of positive-time
vorticity representatives is arbitrary. -/
theorem transfer (dom : Domain Ω Γ) (hκ : 0 < κ) (hs : s ≤ b) (hb : b ≤ T)
    (hd : d = T-s) (hu : ∀ t, r.U t = u.U (s+t)) (hv : ∀ t, r'.U t = v.U (s+t))
    (p : PositiveCurl u b) (q : PositiveCurl v b) (P : CurlPath r) (Q : CurlPath r')
    (h : ∀ t ∈ Icc 0 d, ‖P.z t-Q.z t‖^2 + κ * cost (P.G-Q.G) 0 t ≤ C) :
    (⨆ t : Icc b T, ‖strongValue Ω (u.U t) - strongValue Ω (v.U t)‖^2) +
      (∫ t in Icc b T, ‖p.G t-q.G t‖^2) ≤
      (‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 + κ⁻¹) * C := by
  let : Nonempty (Icc b T) := ⟨⟨b,left_mem_Icc.mpr hb⟩⟩
  rw [add_mul]
  apply add_le_add
  · refine ciSup_le (fun t => ?_)
    have ht : t.val-s ∈ Icc 0 d :=
      ⟨sub_nonneg.mpr (hs.trans t.property.1),(sub_le_sub_right t.property.2 _).trans hd.ge⟩
    have hc := (le_add_of_nonneg_right
      (mul_nonneg hκ.le (cost_nonneg (P.G-Q.G) 0 (t.val-s)))).trans (h _ ht)
    refine (reconstruction_sq dom _ _).trans ?_
    rw [(strong_observation hs hd hu P t.property).2,(strong_observation hs hd hv Q t.property).2]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  · have ht : d ∈ Icc 0 d := right_mem_Icc.mpr ((sub_nonneg.mpr (hs.trans hb)).trans hd.ge)
    exact (gradient_cost_le hs hb hd hu hv p q P Q).trans
      ((le_inv_mul_iff₀ hκ).mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans (h d ht)))

/-- Delayed continuous representative, with no endpoint ambiguity. -/
theorem continuous_strong (p : PositiveCurl u b) (dom : Domain Ω Γ) :
    ContinuousOn (fun t => strongValue Ω (u.U t)) (Icc b T) ∧
    ∀ t ∈ Icc b T, val Ω (strongValue Ω (u.U t)) = u.U t ∧
      curl Ω (strongValue Ω (u.U t)) = p.z t := by
  have hv (t : ℝ) (ht : t ∈ Icc b T) := val_strongValue (p.strong t ht)
  have hz (t : ℝ) (ht : t ∈ Icc b T) := p.value t ht _ (hv t ht)
  refine ⟨((reconstruction dom.curl_bijective).continuous.comp_continuousOn
    p.continuous).congr ?_,fun t ht => ⟨hv t ht,hz t ht⟩⟩
  intro t ht
  exact (reconstruction_curl dom.curl_bijective _).symm.trans
    (congrArg (reconstruction dom.curl_bijective) (hz t ht))

end SingleControl.Theorems.IntegratedCurl
