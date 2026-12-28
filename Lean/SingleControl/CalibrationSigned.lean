module
public import SingleControl.CalibrationSubtract
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulsePhysicalLoad
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The physical flux with an arbitrary signed pulse -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

variable {dom : Domain Ω Γ} {Q : ι → ℝ → Scalar Ω}
  {L R : ι → ℝ → H Ω} {U : ℝ → H Ω} {d : ι → H Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {t : ℝ} {u : ℝ → X Ω}
  {old moved incoming : ι → Scalar Ω}

variable {Y : ℝ → H Ω} {V : H Ω} {Z W : ℝ → Scalar Ω} {σ : ι → ℝ → ℝ}
open SingleControl.Pulse.Cartesian.Flux

def signedDrift (σ : ℝ → ℝ) (V : H Ω) (z : ℝ → Scalar Ω) (t : ℝ) :=
  σ t • Flux.term (z t) V

def signedTotal (dom : Domain Ω Γ) (σ : ℝ → ℝ) (V : H Ω) (P Z : ℝ → Scalar Ω)
    (Y : ℝ → H Ω) (t : ℝ) :=
  signedDrift σ V Z t + Flux.residual dom (P t) (Z t) (Y t)

private theorem split_vector (a c b : ℝ) (u v y w : Vec) :
    (a + c) • ((u+v)+y+b • w) - b • (c • w) -
      (b • (a • w) + (a • v + c • (y+(u+v)))) = a • (u+y) := by
  simp only [add_smul,smul_add,smul_comm b a,smul_comm b c]
  abel

theorem signed_split {r z q : Scalar Ω} {Y F : H Ω} {b : ℝ} (a : Advects dom r Y V b F) (h : r = z + q)
    (hV : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C) (hc : 0 ≤ C)
    (hv : Valid dom q z Y) :
    Advects dom z Y V 0 (F - b • term q V -
      (b • term z V + residual dom q z Y)) := by
  subst r
  have hz := (bounded z hc hV).1.ae
  have hq := (bounded q hc hV).1.ae
  filter_upwards [a,hv.pointwise,hz,hq,Lp.coeFn_add z q,
    Lp.coeFn_add (recover dom z) (recover dom q),Lp.coeFn_smul b (term q V),
    Lp.coeFn_smul b (term z V),
    Lp.coeFn_add (b • term z V) (residual dom q z Y),
    Lp.coeFn_sub F (b • term q V),
    Lp.coeFn_sub (F - b • term q V) (b • term z V + residual dom q z Y)]
    with x hx hr hz' hq' he hK h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.sub_apply,h₄,Pi.sub_apply,hx,h₃,Pi.add_apply,h₁,Pi.smul_apply,h₂,Pi.smul_apply,
    hz',hq',hr,he,Pi.add_apply,map_add,hK,Pi.add_apply,zero_smul,add_zero]
  exact split_vector _ _ _ _ _ _ _


theorem split_signed {F : ℝ → H Ω} (hp : Packed T Δ p)
    (hV : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C) (hc : 0 ≤ C)
    (hf : ∀ᵐ t ∂time T, Advects dom (W t) (Y t) V (pulseField p σ t) (F t))
    (hv : ∀ i, ∀ᵐ t ∂volume.restrict (times (p i).stop (p i).r),
      Valid dom (Q i t) (remainder p Q W t) (Y t)) :
    ∀ᵐ t ∂time T, Advects dom (remainder p Q W t) (Y t) V 0
      (F t - pulseField p (fun i => signedDrift (σ i) V (Q i)) t -
        pulseField p (fun i => signedTotal dom (σ i) V (Q i) (remainder p Q W) Y) t) := by
  have hh : ∀ᵐ t ∂time T, ∀ i, t ∈ times (p i).stop (p i).r →
      Valid dom (Q i t) (remainder p Q W t) (Y t) :=
    ae_all_iff.mpr fun i => ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp (hv i))
  filter_upwards [hf,open_windows p T,hh] with t ha hs h
  by_cases ht : ∃ i, t ∈ (p i).window
  · obtain ⟨i,hi⟩ := ht
    rw [field_inside hp hi hs] at ha
    rw [field_inside hp hi hs,field_inside hp hi hs]
    have he : W t = remainder p Q W t + Q i t := by
      rw [remainder,active_during hp hi,sub_add_cancel]
    exact signed_split ha he hV hc (h i ((hs i).mpr hi))
  · push Not at ht
    rw [field_outside ht hs] at ha
    rw [field_outside ht hs,field_outside ht hs,sub_zero,sub_zero,
      remainder,active_off ht,sub_zero]
    exact ha


end SingleControl.Calibration
