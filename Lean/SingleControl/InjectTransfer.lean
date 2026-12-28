module
public import SingleControl.InjectPackets
public import SingleControl.InjectCutoff
public import SingleControl.AverageMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Action of the packet kernel on square-integrable vorticity -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


def columns (q : Fin (n+1) → Scalar Ω) : Fin (n+1) → Plane → ℝ := fun j => ⇑(q j)

def weighted (q : Fin (n+1) → Scalar Ω) (c : Fin (n+1) → ℝ) := ∑ j, c j • q j

theorem weighted_ae (q : Fin (n+1) → Scalar Ω) (v : Fin (n+1) → ℝ) :
    ⇑(weighted q v) =ᵐ[μ] combine (columns q) v := by
  have hs (j) := Lp.coeFn_smul (v j) (q j)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => v j • q j),ae_all_iff.mpr hs]
    with x hx hh
  rw [weighted,hx,Finset.sum_apply,combine]
  exact Finset.sum_congr rfl (fun j _ => by rw [hh j]; rfl)

theorem weighted_continuous (q : Fin (n+1) → Scalar Ω) :
    Continuous (weighted q) := by
  unfold weighted
  exact continuous_finsetSum _ (fun j _ => (continuous_apply j).smul continuous_const)

def command (Ω : Set Plane) (A : ℝ) (h : Fin (n+1) → Plane → ℝ)
    (q : Fin (n+1) → Scalar Ω) (v : Fin (n+1) → ℝ) :=
  coefficients (pairing (volume.restrict Ω) h (columns q)) (A • v)

theorem command_continuous (A : ℝ) (h : Fin (n+1) → Plane → ℝ) (q : Fin (n+1) → Scalar Ω) :
    Continuous (command Ω A h q) :=
  (Ages.continuous _).comp (continuous_id.const_smul A)

variable [IsFiniteMeasure (volume.restrict Ω)]

def Selector.operator (s : Selector μ A B w h (columns q)) :=
  Grid.transfer s.kernel.source s.kernel.target

theorem Selector.exact_average (s : Selector μ A B w h (columns q)) (v : Fin (n+1) → ℝ) :
    ⇑(s.operator (weighted q (command Ω A h q v))) =ᵐ[μ] combine w v := by
  let c := command Ω A h q v
  have he : average μ A w h (combine (columns q) c) = combine w v := s.recover v
  refine (s.kernel.formula (weighted q c)).trans ?_
  rw [← he]
  refine Eventually.of_forall (fun x => integral_congr_ae ?_)
  filter_upwards [weighted_ae q c] with y hy
  rw [hy]

theorem Selector.error (s : Selector μ A B w h (columns q)) (v : Fin (n+1) → ℝ)
    {x y : Scalar Ω} (hy : ⇑y =ᵐ[μ] combine w v) :
    ‖s.operator x-y‖ ≤ ‖x-weighted q (command Ω A h q v)‖ := by
  have he : y = s.operator (weighted q (command Ω A h q v)) :=
    Lp.ext (hy.trans (s.exact_average v).symm)
  rw [he,← map_sub]
  exact (s.operator.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (Grid.transfer_norm _ _))

end SingleControl.Injection
