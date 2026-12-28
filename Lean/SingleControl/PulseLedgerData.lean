module

public import SingleControl.PulseKineticRate
public import SingleControl.PulseLedgerJump
public import SingleControl.PulseGronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy and peak functions for one fixed grid

The sample and packet estimates are local at each slot. There is no
global sample sum in these hypotheses.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K h γ β C : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T} {U : ℝ → H Ω}
  {d : ι → H Ω} {S : ι → ℝ} {dom : Domain Ω Γ}

structure Kinetic (γ h β C : ℝ) (p : ι → Slot) (S : ι → ℝ)
    (l : VelocityInterpolation Ω K) (B : V Ω T →L[ℝ] Load Ω T)
    (F : Load Ω T) (u : V Ω T) (R : ι → ℝ → H Ω)
    (U : ℝ → H Ω) (d : ι → H Ω) : Prop where
  schedule : History.Started Finset.univ (begins p) (ends p) γ h T
  nn : 0 ≤ C
  sample_nn : ∀ i, 0 ≤ S i
  sample : ∀ i, h*(1+S i)^2 ≤ β*(h + ∫ r in History.pre (begins p) γ h i, ‖curl Ω (u r)‖^2)
  field : SquareField p R
  mass : ∀ i, (∫ r in Flux.times (p i).stop (p i).r, ‖R i r‖) ≤ 2*C^2*h*(1+S i)
  jump : ∀ i m, 0 ≤ m → ‖U (ends p i)‖ ≤ m →
    max (jumpWork (ends p) d U i) 0 ≤ jumpFactor Ω C*(h*((1+S i)*m+(1+S i)+1+h*(1+S i)^2))
  balance : JumpLaw T u (pulseRate (rhs l 1 u (F+B u)) p R) U (ends p) d

namespace Kinetic

def energy (dom : Domain Ω Γ) (M : ℝ) (p : ι → Slot)
    (F : Load Ω T) (u : V Ω T) (R : ι → ℝ → H Ω) (U : ℝ → H Ω) (d : ι → H Ω) :=
  majorant U (ends p) d (expense dom M u F p R)

def peak (p : ι → Slot) (E : ℝ → ℝ) (t : ℝ) (i : ι) := √(E (min t (ends p i)))

def cost (h : ℝ) (p : ι → Slot) (S : ι → ℝ) (E : ℝ → ℝ) (t : ℝ) :=
  History.cost (arrived (begins p) t) (fun i => 1+S i) (peak p E t) h

theorem en_nonneg (dom : Domain Ω Γ) (M : ℝ) (t : ℝ) :
    0 ≤ energy dom M p F u R U d t :=
  majorant_nonneg U _ _ (expense_nonneg dom M u F p R) t

variable (a : Kinetic γ h β C p S l B F u R U d)
include a

theorem en_mono (dom : Domain Ω Γ) (M : ℝ) :
    MonotoneOn (energy dom M p F u R U d) (Icc 0 T) :=
  majorant_mono U _ _ (expense_integrable dom M u F a.field) (expense_nonneg dom M u F p R)

theorem controls (dom : Domain Ω Γ) (hb : Bounded B M) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t‖^2 + (∫ r in Ioc 0 t, ‖curl Ω (u r)‖^2) ≤ energy dom M p F u R U d t :=
  a.balance.majorize dom (expense_integrable dom M u F a.field)
    (rhs_expense dom l hb u F p R) t ht

theorem point (dom : Domain Ω Γ) (hb : Bounded B M) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t‖^2 ≤ energy dom M p F u R U d t :=
  (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans (a.controls dom hb t ht)

theorem velocity (dom : Domain Ω Γ) (hb : Bounded B M) :
    ∀ᵐ r ∂time T, ‖val Ω (u r)‖^2 ≤ energy dom M p F u R U d r := by
  filter_upwards [a.balance.agrees,ae_restrict_mem measurableSet_Icc] with r hr h
  exact hr ▸ a.point dom hb r h

theorem at_peak (dom : Domain Ω Γ) (hb : Bounded B M) {t : ℝ} (ht : t ∈ Icc 0 T) (i : ι) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t ∩ Flux.times (p i).stop (p i).r),
      ‖val Ω (u r)‖ ≤ peak p (energy dom M p F u R U d) t i := by
  have hs : Ioc 0 t ∩ Flux.times (p i).stop (p i).r ⊆ Icc 0 T :=
    inter_subset_left.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (a.velocity dom hb),
    ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Icc)] with r hv hr
  have hr' : r ≤ min t (ends p i) := le_min hr.1.2 hr.2.2
  refine (Real.le_sqrt (norm_nonneg _) (en_nonneg dom M _)).mpr (hv.trans ?_)
  exact a.en_mono dom M (hs hr) ⟨(hs hr).1.trans hr',(min_le_left _ _).trans ht.2⟩ hr'

theorem cost_nonneg (E : ℝ → ℝ) (t : ℝ) : 0 ≤ cost h p S E t := by
  refine Finset.sum_nonneg fun i _ => ?_
  have := a.sample_nn i
  have := a.schedule.step
  unfold peak
  positivity

end Kinetic
end SingleControl.Pulse.Cartesian
