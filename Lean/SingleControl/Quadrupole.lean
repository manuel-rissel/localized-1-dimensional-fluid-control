module
public import SingleControl.QuadrupoleAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Angular differentiation and the disk example -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

open Real

def point (r θ : ℝ) : Plane := (r*cos θ,r*sin θ)

theorem point_inside {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    point r θ ∈ Chart.disk := by
  rw [Chart.circle_mem,Chart.circle,point]
  simp only [mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  nlinarith [hr.1,hr.2]

def component (v : Plane) (θ : ℝ) := v.1*cos θ + v.2*sin θ

theorem angular_deriv (r θ : ℝ) :
    deriv (psi ∘ point r) θ = fderiv ℝ psi (point r θ) (-r*sin θ,r*cos θ) := by
  have hp : HasDerivAt (point r) (-r*sin θ,r*cos θ) θ := by
    rw [neg_mul,← mul_neg]
    exact ((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r)
  exact ((psi_smooth.differentiable (by simp) (point r θ)).hasFDerivAt.comp_hasDerivAt θ hp).deriv

theorem radial_component {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    component (Tests.field test (point r θ)) θ =
      -r⁻¹ * deriv (psi ∘ point r) θ := by
  have he : ((-r*sin θ,r*cos θ) : Plane) =
      (-r*sin θ) • ((1,0) : Plane) + (r*cos θ) • ((0,1) : Plane) := by
    ext <;> simp
  rw [field (point_inside hr θ),component,angular_deriv,he,map_add,map_smul,map_smul]
  simp only [Extension.field,smul_eq_mul]
  have hn := hr.1.ne'
  field_simp
  ring

/-- The explicit disk example in the same test subspace as the local stress lemma. -/
theorem quadrupole :
    Tests.ζ test = zeta ∧ tsupport zeta ⊆ D ∧
    (∀ p : Four, (∫ x in Chart.disk, p.eval x * vorticity x) = 0) ∧
    planarLap psi = zeta ∧ (∀ p ∈ frontier Chart.disk, psi p = 0) ∧
    (∀ r θ, zeta (point r θ) = -h r * sin (2*θ) ∧
      psi (point r θ) = r^2 * g r * sin (2*θ)) ∧
    g 1 = 0 ∧ StrictAntiOn g (Icc 0 1) ∧
    (∀ r ∈ Ioo (0:ℝ) 1, Tests.field test (0,r) = (0,2*r*g r) ∧
      0 < (Tests.field test (0,r)).2) ∧
    ((0,0.54) : Plane) ∈ frontier D ∧ 0 < (Tests.field test (0,0.54)).2 :=
  ⟨test_scalar,zeta_sub,moments,laplace,psi_wall,polar,g_zero,g_strict,
    fun _ hr => outward hr,crossing⟩

end SingleControl.Quadrupole
