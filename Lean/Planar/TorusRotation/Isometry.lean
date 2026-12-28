module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Rule
public import Planar.TwoDisk.Interactions

/-! # An order-one reconstruction bound for compact chart tests -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Planar.Interior
open Planar.Interior.TwoDisk (Supported Steady Core Separates rotate)
open PhysicalStress (divergence)
open GlobalVectorCalculus (planarCurl)
open LocalTorusForcing (toTorus toTorus_shift toTorus_surjective toTorus_continuous)
open PhysicalMean (quotient quotient_toTorus)
open PeriodicVortices (periodizeVector periodizeVector_shift)
open Periodization (periodize shift Lattice)
open scoped Real ComplexConjugate
local notation "P" => (ℝ × ℝ)
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed
variable {O K : Set P} {u v w : P → P} {f g : P → ℝ} {x p z : P} {α q : ℂ}
variable {A : Submodule ℝ H1} {U V W : SmoothField}
variable {s S t r a b ρ R L : ℝ}
open AdjointScalar (curl scalars velocity encode velocity_unique mean mean_curl)
open LocalizedBoundary (Vorticity TestSpace representative representative_represents)
open LinearizedVorticityOperator (mixed_divergence mixed_mean_zero)
open scoped InnerProductSpace

theorem Flat.sq_periodize (ho : Flat O) (hs : tsupport f ⊆ O) (x : P) :
    (periodize 1 f x)^2 = periodize 1 (fun y => (f y)^2) x := by
  have hsq : tsupport (fun y => (f y)^2) ⊆ O :=
    (closure_mono (show Function.support (fun y => (f y)^2) ⊆ Function.support f from
      fun _ hy h => hy (by simp [h]))).trans hs
  by_cases hx : toTorus x ∈ toTorus '' O
  · obtain ⟨y,hy,he⟩ := hx
    obtain ⟨k,rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles _ _).mp he.symm
    rw [Periodization.periodize_shift,Periodization.periodize_shift,
      ho.periodize_eq hs hy,ho.periodize_eq hsq hy]
  · have h₀ (n : Lattice) : f (x+shift 1 n) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx ⟨_,hs h,toTorus_shift _ _⟩)
    simp [periodize,h₀]

/-- Periodization on compact smooth representatives. -/
def periodicTest (O : Set P) : TestSpace O →ₗ[ℝ] scalars where
  toFun q := ⟨periodize 1 (representative O q),
    Periodization.contDiff_periodize zero_lt_one (representative_represents q).2.1
      (representative_represents q).1, Periodization.periodize_shift _ _⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [map_add]
    exact Periodization.periodize_add zero_lt_one (representative_represents u).2.1
      (representative_represents v).2.1
  map_smul' c u := by
    apply Subtype.ext
    simp only [map_smul]
    exact Periodization.periodize_smul_const 1 _ c

theorem encoded_norm (f : scalars) :
    ‖realize 0 (encode f)‖ ^ 2 = ∫ x in PhysicalEnergy.unitCell, (f.val x)^2 := by
  have hz (r : ℝ) (h : r = 0) (u : Sobolev r) : ‖u‖ = ‖u.val‖ := by
    subst r
    exact SobolevScale.norm_zero_eq_underlying _
  rw [hz _ (Nat.cast_zero (R := ℝ))]
  change ‖PhysicalEnergy.physicalL2 _ (smooth (encode f)) (periodic _)‖^2 = _
  rw [PhysicalEnergy.physicalL2_norm_sq]
  simp [PhysicalEnergy.energyDensity,encode]

theorem Flat.periodic_isometry (ho : Flat O) (q : TestSpace O) :
    ‖realize 0 (encode (periodicTest O q))‖ = ‖q‖ := by
  obtain ⟨hf,hc,hi,he⟩ := representative_represents q
  let f := representative O q
  have hm : HasCompactSupport (fun x => (f x)^2) := hc.comp_left (g := fun x => x^2) (by norm_num)
  have hu := PeriodizationUnfolding.integral_periodize_closedCell (hf.continuous.pow 2) hm 0 0
  rw [zero_add] at hu
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),encoded_norm]
  change (∫ x in PhysicalEnergy.unitCell, (periodize 1 f x)^2) = ‖q.val‖^2
  simp_rw [ho.sq_periodize (show tsupport f ⊆ O from hi)]
  refine hu.trans ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have h : ∫ x in O, (f x)^2 = ∫ x, (f x)^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [show f x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hi h))]
    norm_num
  refine h.symm.trans (integral_congr_ae ?_)
  filter_upwards [he] with x hx
  change (representative O q x)^2 = _
  rw [hx,Real.inner_apply,pow_two]

def recover (ho : Flat O) : TestSpace O →L[ℝ] H1 :=
  ((realize 1).comp (velocity.comp (periodicTest O))).mkContinuous 2 fun q =>
    (AdjointScalar.velocity_bound 0 (periodicTest O q)).trans_eq
      (congrArg (2 * ·) (ho.periodic_isometry q))

end Planar.TorusCriterion
