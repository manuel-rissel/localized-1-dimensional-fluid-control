module
public import SingleControl.PeriodicBalanceEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Physical loads in the complex Fourier representation -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

def realFields : Submodule ℝ L2 where
  carrier := {u | IsReal u}
  zero_mem' := (show Velocity 0 from zero_mem).1
  add_mem' := by
    intro u v hu hv i
    change IsReal u at hu
    change IsReal v at hv
    filter_upwards [hu i,hv i,Lp.coeFn_add (u i) (v i)] with q hu' hv' hs
    change (starRingEnd ℂ) ((u i + v i) q) = (u i + v i) q
    rw [hs,Pi.add_apply,map_add,hu',hv']
  smul_mem' := by
    intro c u hu i
    change IsReal u at hu
    filter_upwards [hu i,Lp.coeFn_smul c (u i)] with q hu' hs
    change (starRingEnd ℂ) ((c • u i) q) = (c • u i) q
    rw [hs,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,hu']

theorem closed_real : IsClosed (realFields : Set L2) := by
  have he : (realFields : Set L2) = (PeriodL2.pullback period_pos) ⁻¹'
      {w | TorusReal.IsReal w} :=
    Set.ext fun u => (PeriodL2.isReal_pullback_iff period_pos u).symm
  rw [he]
  exact RealSobolevReality.isClosed_isReal.preimage (PeriodL2.pullback period_pos).continuous

theorem inner_pair (x y : L2) : inner ℝ x y = pairing x y := by
  have h : ‖x-y‖^2 = ‖x‖^2 - 2 * pairing x y + ‖y‖^2 := norm_sub_sq (𝕜 := ℂ) x y
  linarith only [h,norm_sub_sq_real x y]

/-- The ambient Fourier space allows complex coefficients. The real Hilbert
projection leaves every pairing against an actual velocity unchanged. -/
theorem real_projection :
    ∃ P : L2 →L[ℝ] L2, (∀ u, IsReal (P u)) ∧
      ∀ u v, IsReal v → pairing (P u) v = pairing u v := by
  let : IsClosed (realFields : Set L2) := closed_real
  let : CompleteSpace realFields := IsClosed.completeSpace_coe
  refine ⟨realFields.starProjection,?_,?_⟩
  · intro u
    rw [Submodule.starProjection_apply]
    exact (realFields.orthogonalProjectionOnto u).property
  intro u v hv
  have he := Submodule.starProjection_inner_eq_zero u v (show v ∈ realFields from hv)
  rw [inner_sub_left] at he
  have hh := (sub_eq_zero.mp he).symm
  rw [inner_pair,inner_pair] at hh
  exact hh

variable {T ν : ℝ} {x : L2} {u f g : ℝ → L2} {y : ℝ → V1}
local notation "μ" => volume.restrict (Icc (0:ℝ) T)

theorem square (hf : MemLp f 2 μ) : MemL2Hs 0 T f := by
  refine ⟨hf.aestronglyMeasurable,.of_forall (fun _ => SobolevNorm.memHs_zero _),?_⟩
  simp only [SobolevNorm.hsNorm_zero,ordinaryL2Norm,mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul _

theorem Equation.force_congr (h : Equation ν T x f u y)
    (hg : ∀ t v, IsReal v → pairing (g t) v = pairing (f t) v) :
    Equation ν T x g u y where
  initial := h.initial
  continuous := h.continuous
  solenoidal := h.solenoidal
  energy := h.energy
  weak := by
    intro v χ hχ hs
    have hv : IsReal v.val.val := (show Velocity v.val.val from v.property).1
    simp only [fun t => hg t _ hv]
    exact h.weak v χ hχ hs

end SingleControl.PeriodicBalance
