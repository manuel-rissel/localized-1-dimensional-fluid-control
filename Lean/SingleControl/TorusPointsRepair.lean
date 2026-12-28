module
public import SingleControl.TorusPointsCurl

/-! # Changing the radial moment with a compact stream -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open ZeroMeanTests GreenLerayProjection GlobalVectorCalculus LocalCoreTransport
open Planar.Interior
open RealSmoothSobolev (SmoothField smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.AdjointScalar (curl)
variable {w : ℙ → ℙ} {f g : ℙ → ℝ}

open LocalizedBoundary
def radial : Four := ⟨0,0,0,1⟩

theorem only_radial (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h₁ : (∫ y, (w y).1) = 0) (h₂ : (∫ y, (w y).2) = 0) (p : Four) :
    (∫ y, p.eval y * planarCurl w y) =
      p.radial * ∫ y, radial.eval y * planarCurl w y := by
  let a : Four := ⟨p.constant,p.first,p.second,0⟩
  have h (y) : p.eval y * planarCurl w y =
      a.eval y * planarCurl w y + p.radial * (radial.eval y * planarCurl w y) := by
    simp only [a,radial,Four.eval]
    ring
  have hi := fun q => test_integrable q (planarCurl_contDiff hw) (compact_curl hc)
  simp_rw [h]
  rw [integral_add (hi a) ((hi radial).const_mul _),integral_const_mul,affine_vanish
    (p := a) rfl hw hc h₁ h₂,zero_add]

def cost (w : ℙ → ℙ) := (∫ y, radial.eval y * planarCurl w y) / 4

def repair (w : ℙ → ℙ) (f : ℙ → ℝ) := planarCurl w - cost w • planarLap f

theorem repair_zero (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h₁ : (∫ y, (w y).1) = 0) (h₂ : (∫ y, (w y).2) = 0)
    (hf : IsTest O f) (hz : (∫ y, f y) = 1) (p : Four) :
    (∫ y, p.eval y * repair w f y) = 0 := by
  have ha := test_integrable p (planarCurl_contDiff hw) (compact_curl hc)
  have hb := test_integrable p (planarLap_smooth hf.1)
    (hf.2.1.of_isClosed_subset (isClosed_tsupport _) (planarLap_support f))
  have he (y) : p.eval y * repair w f y = p.eval y * planarCurl w y -
      cost w * (p.eval y * planarLap f y) := by
    simp only [repair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [integral_sub ha (hb.const_mul _),integral_const_mul,only_radial hw hc h₁ h₂,
    integral_four_lap p hf.1 hf.2.1,hz,cost]
  ring

theorem repair_test (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ O) (hf : IsTest O f) : IsTest O (repair w f) := by
  have hk := hf.2.1.of_isClosed_subset (isClosed_tsupport _) (planarLap_support f)
  have ht : IsTest O (planarCurl w) :=
    ⟨planarCurl_contDiff hw,compact_curl hc,(planarCurl_tsupport_subset w).trans hs⟩
  exact ht.sub_smul ⟨planarLap_smooth hf.1,hk,(planarLap_support _).trans hf.2.2⟩ (cost w)

end SingleControl.TorusPoints

