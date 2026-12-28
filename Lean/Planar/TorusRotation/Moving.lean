module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Curl

/-! # Time derivatives of compact vortices in an injective chart -/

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

open GlobalBackgroundEvolution (timeDerivative timeDerivative_contDiff timeDerivative_periodic)
open LinearizedEulerReconstruction (divergence_hasDerivAt)
open LinearizedVorticityEvolution (vorticity_hasDerivAt)
open PhysicalMeanDerivative (physicalMean_hasDerivAt)

variable {Y : ℝ → SmoothField} {vortex : ℝ → P → P}

/-- Joint smoothness for genuine periodic representatives. -/
def Joint (Y : ℝ → SmoothField) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry (fun t => (Y t).val))

theorem joint_of_chart (ho : IsOpen O)
    (hv : ContDiff ℝ ∞ (Function.uncurry vortex))
    (hk : IsCompact K) (hi : K ⊆ O)
    (he : ∀ t, EqOn (Y t).val (vortex t) O)
    (hs : ∀ t, tsupport (onTorus (Y t)) ⊆ toTorus '' K) : Joint Y := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : toTorus x ∈ toTorus '' K
  · obtain ⟨y,hy,heq⟩ := hx
    obtain ⟨k,rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles _ _).mp heq
    have hm : ContDiff ℝ ∞ (fun z : ℝ × P => (z.1,z.2+shift 1 k)) :=
      contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
    have hm' : Continuous (fun z : ℝ × P => z.2+shift 1 k) :=
      continuous_snd.add continuous_const
    apply (hv.comp hm).contDiffAt.congr_of_eventuallyEq
    filter_upwards [((ho.preimage hm').eventually_mem
      (show (t,x) ∈ _ from hi hy))] with z hz
    exact ((periodic (Y z.1) z.2 k).symm.trans (he _ hz))
  · have hc := (hk.image toTorus_continuous).isClosed
    have hu := hc.isOpen_compl.preimage (toTorus_continuous.comp
      (continuous_snd (X := ℝ) (Y := P)))
    refine (contDiffAt_const (c := (0:P))).congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually_mem (show (t,x) ∈ _ from hx)] with z hz
    change onTorus (Y z.1) (toTorus z.2) = 0
    exact image_eq_zero_of_notMem_tsupport
      (show toTorus z.2 ∉ tsupport (onTorus (Y z.1)) from fun hh => hz (hs _ hh))

def Joint.dot (hj : Joint Y) (t : ℝ) : SmoothField :=
  ⟨timeDerivative (fun t => (Y t).val) t,timeDerivative_contDiff _ hj t,
    timeDerivative_periodic _ hj (fun _ => periodic _) t⟩

theorem Joint.deriv (hj : Joint Y) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => realize n (Y s)) (realize n (hj.dot t)) t :=
  SmoothSobolevFamily.hasDerivAt_planarSobolev n _ hj (fun _ => periodic _) t

theorem Joint.sol (hj : Joint Y) (hs : ∀ t, Y t ∈ solenoidalFields) (t : ℝ) :
    hj.dot t ∈ solenoidalFields := by
  intro x
  have he : (fun s => divergence (Y s).val x) = fun _ => 0 := funext fun s => hs s x
  have hd := divergence_hasDerivAt _ hj t x
  rw [he] at hd
  exact hd.unique (hasDerivAt_const t 0)

theorem Joint.mean (hj : Joint Y) (hm : ∀ t, physicalMean (Y t) = 0) (t : ℝ) :
    physicalMean (hj.dot t) = 0 := by
  have hd := physicalMean_hasDerivAt _ hj t
  rw [show (fun t => physicalMean (Y t)) = fun _ => 0 from funext hm] at hd
  exact hd.unique (hasDerivAt_const t 0)

theorem Joint.curl (hj : Joint Y) (t : ℝ) (x : P) :
    HasDerivAt (fun s => planarCurl (Y s).val x) (planarCurl (hj.dot t).val x) t :=
  vorticity_hasDerivAt _ hj t x

/-- The jointly smooth family obtained after wrapping the compact vortex. -/
theorem moving (ho : Flat O) (hr : 0 < r) (hz : 𝔻 (χ q) r ⊆ O)
    (hv : Supported (𝔻 (χ q) r) v) :
    ∃ Y : ℝ → SmoothField, Joint Y ∧
      ∀ t, Represents O (rotate q (Shifts.phase t) v) (Y t) := by
  have h (t : ℝ) := (hv.turn hr (Passage.phase_norm t)).mono hz
  let Y := fun t => wrap (h t)
  have he (t : ℝ) := ho.rep (h t)
  obtain ⟨K,hK,hsub,hK'⟩ := TwoDisk.uniform_support hv hr
  exact ⟨Y,joint_of_chart ho.isOpen (TwoDisk.rotate_phase_smooth hv.smooth q) hK (hsub.trans hz)
    (fun t => (he t).eq) (fun t => (wrap_support (h t)).trans (image_mono (hK' t))),he⟩

end Planar.TorusCriterion
