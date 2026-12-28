module

public import SingleControl.Theorems.CountingRemoval
public import FlowAnalysis.PeriodicSourceLift
import Mathlib.Tactic.Linarith

/-! # Periodicity forces the four-moment density to be constant -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open Planar.Interior Shifts
open Periodization (periodize shift Lattice)
open PeriodicSourceLift (liftScalar liftScalar_contDiff liftScalar_hasCompactSupport periodize_liftScalar)
open AdjointScalar (scalars)
open scoped Topology ContDiff
local notation "P" => (ℝ × ℝ)

variable {f : P → ℝ} {L : periodicL2 →L[ℝ] ℝ} {p : Four}

/-- A lattice translate of a test has exactly the same periodization. -/
theorem periodize_move (g : P → ℝ) (n : Lattice) :
    periodize 1 (move g (shift 1 n)) = periodize 1 g := by
  funext x
  rw [← Periodization.periodize_shift 1 (move g (shift 1 n)) x n]
  unfold periodize move
  simp only [add_right_comm x (shift 1 n),add_sub_cancel_right]

theorem Density.translate (h : Density L univ f) (n : Lattice) :
    Density L univ (fun x => f (x + shift 1 n)) := by
  intro g hg hc _
  have he : periodicTestOf (move_smooth hg (shift 1 n)) (move_compact hc _) =
      periodicTestOf hg hc := Subtype.ext (periodize_move g n)
  rw [← he,h _ (move_smooth hg _) (move_compact hc _) (subset_univ _)]
  rw [← integral_add_right_eq_self (fun x => f x * move g (shift 1 n) x) (shift 1 n)]
  simp only [move,add_sub_cancel_right]

theorem Density.periodic (h : Density L univ f) (hf : Continuous f) (n : Lattice) (x : P) :
    f (x + shift 1 n) = f x := by
  have hg := hf.comp (continuous_id.add (continuous_const (y := shift 1 n)))
  have h₀ := (h.translate n).unique h isOpen_univ isOpen_univ
    hg.locallyIntegrable hf.locallyIntegrable
  exact Measure.eqOn_open_of_ae_eq h₀ (isOpen_univ.inter isOpen_univ)
    hg.continuousOn hf.continuousOn (show x ∈ univ ∩ univ from ⟨trivial,trivial⟩)

theorem periodic_constant (h : Density L univ p.eval) : p.eval = fun _ => p.constant := by
  have h₁ := h.periodic p.continuous (1,0) 0
  have h₂ := h.periodic p.continuous (-1,0) 0
  have h₃ := h.periodic p.continuous (0,1) 0
  simp [shift,Four.eval,Planar.Profile.sq] at h₁ h₂ h₃
  have hr : p.radial = 0 := by linarith
  have hx : p.first = 0 := by linarith
  have hy : p.second = 0 := by linarith
  funext x
  simp [Four.eval,hx,hy,hr]

/-- A smooth torus test is the periodization of a compact smooth test on
the plane. The constant distribution acts by the scalar mean. -/
theorem density_mean (h : Density L univ p.eval) (q : scalars) :
    L (smoothImage q) = p.constant * AdjointScalar.mean q := by
  have hg := liftScalar_contDiff q.property.1
  have hc := liftScalar_hasCompactSupport q.val
  have he : periodize 1 (liftScalar q.val) = q.val :=
    funext (periodize_liftScalar _ q.property.2)
  have he' : periodicTestOf hg hc = q := Subtype.ext he
  have hi : (∫ x, liftScalar q.val x) = AdjointScalar.mean q := by
    have ha := PeriodizationUnfolding.integral_periodize_closedCell hg.continuous hc 0 0
    rw [he,zero_add] at ha
    exact ha.symm
  have hx := h _ hg hc (subset_univ _)
  rwa [he',periodic_constant h,integral_const_mul,hi] at hx

end SingleControl.Counting
