module
public import SingleControl.QuadrupoleStream
public import Planar.InteriorProof.Convection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Identification of the quadrupole with a test velocity in the energy proof -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

open Planar

theorem zeta_L2 : MemLp zeta 2 (volume.restrict Chart.disk) :=
  zeta_smooth.continuous.memLp_of_hasCompactSupport zeta_compact

def vorticity : Scalar Chart.disk := zeta_L2.toLp _

theorem vorticity_ae : ⇑vorticity =ᵐ[volume.restrict Chart.disk] zeta :=
  zeta_L2.coeFn_toLp

theorem vorticity_represents : Represents vorticity zeta :=
  ⟨zeta_smooth,zeta_compact,zeta_sub.trans disk_sub,vorticity_ae.symm⟩

theorem vorticity_patch : vorticity ∈ patchTests Chart.disk D :=
  ⟨zeta,vorticity_represents,zeta_sub⟩

theorem moments (p : Four) : (∫ x in Chart.disk, p.eval x * vorticity x) = 0 := by
  have hh (x : Plane) (hx : x ∉ Chart.disk) : p.eval x * zeta x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (disk_sub (zeta_sub h))),mul_zero]
  refine Eq.trans ?_ ((setIntegral_eq_integral_of_forall_compl_eq_zero hh).trans
    (zeta_moment p))
  refine integral_congr_ae ?_
  filter_upwards [vorticity_ae] with x hx using congrArg (p.eval x * ·) hx

def test : tests Chart.disk_domain D := by
  let v := reconstruction Chart.disk_domain.curl_bijective vorticity
  have hv : curl Chart.disk v = vorticity := curl_reconstruction _ _
  refine ⟨v,(tests_iff Chart.disk_domain v).mpr
    ⟨hv.symm ▸ vorticity_patch,(moments_iff Chart.disk_domain v).mpr ?_⟩⟩
  intro p
  rw [pairing,hv]
  exact moments p

theorem test_curl : curl Chart.disk test.val = vorticity := curl_reconstruction _ _

theorem test_scalar : Tests.ζ test = zeta := by
  have he := Tests.represents test
  rw [test_curl] at he
  exact he.unique vorticity_represents

theorem test_velocity : EqOn (Tests.velocity test)
    (turn ∘ Spatial.gradient psi) (closure Chart.disk) := by
  have he : Tests.velocity test =ᵐ[volume.restrict Chart.disk] turn ∘ Spatial.gradient psi :=
    (Tests.velocity_ae test).symm.trans (laplace_reconstruction Chart.disk_domain
      psi_smooth psi_wall (by rw [laplace]; exact vorticity_ae))
  have hf := (Tests.velocity_smooth test).continuous
  have hg := turn.continuous.comp (smooth_gradient psi_smooth).continuous
  exact (Measure.eqOn_open_of_ae_eq he Chart.disk_domain.isOpen hf.continuousOn
    hg.continuousOn).closure hf hg

theorem test_mem {E : Submodule ℝ (X Chart.disk)} (he : LocalCurls E D) :
    test.val ∈ E := (tests_le_iff Chart.disk_domain).mpr he test.property

end SingleControl.Quadrupole
