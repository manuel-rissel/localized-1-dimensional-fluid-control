module
public import SingleControl.PulseSlotLift
public import SingleControl.PulseLifted
public import SingleControl.PulseLiftLaw
public import SingleControl.CalibrationSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The lift charge with a time derivative paid in L¹ -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

variable {Ω Γ : Set Plane} {z W ψ Z : Scalar Ω} {G D V P H₀ J : H Ω}
  {A B C R a b e : ℝ} {dom : Domain Ω Γ}

def toll (dom : Domain Ω Γ) (z : Scalar Ω) (V : H Ω) (A B C b e : ℝ) :=
  charge dom z V A B C b + |e| * ‖z‖

theorem drift_cost (h : Wind V) (hl : SmoothLift z D B)
    (hg : DirichletGraph (Z-a • z) (G-a • D))
    (hp : WeakPoisson z ψ H₀) (ha : |a| ≤ A)
    (hw : ‖recover dom (W-Z)‖^2 ≤ C) (hr : factor dom A B ≤ R)
    (ht : Transports Z (air dom W V (a+b)) (P-J)) (F : H Ω) (e : ℝ) :
    TransportLaw (Z-a • z) (G-a • D) (P-G+turnField Ω F+e • H₀)
      (turnField Ω F - a • D) J (toll dom z V A B C b e) R := by
  have h₀ : |(0:ℝ)| ≤ A := by rw [abs_zero]; exact (abs_nonneg _).trans ha
  obtain ⟨X,Y,hx,hy,he⟩ := transport_law h hl hg hp ha h₀ hw hr ht F
  refine ⟨X,Y+e • H₀,hx,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,hg.energy_test hp]
    have hz := norm_inner_le_norm (𝕜 := ℝ) (Z-a • z) z
    rw [Real.norm_eq_abs] at hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg]
    exact (add_le_add hy (mul_le_mul_of_nonneg_left hz (abs_nonneg e))).trans_eq
      (by unfold toll; ring)
  rw [zero_smul,add_zero] at he
  rw [he]
  abel

end SingleControl.Mesh.Energy
