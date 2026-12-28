module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Moving

/-! # The nonlinear rotation equation on the torus -/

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
open AdjointScalar (curl)
open AdjointMean (average)
open LinearizedVorticityOperator (mixed_divergence mixed_mean_zero)
open Shifts (phase phase_arg phase_zero periodic_phase)
open Passage (phase_norm)
variable {Y : ℝ → SmoothField}

/-- The time derivative and the projected mixed term have the same
vorticity up to sign, both in the chart and across its complement. -/
theorem moving_curl (ho : Flat O) (hr : 0 < r) (hz : 𝔻 (χ q) r ⊆ O)
    (hv : Supported (𝔻 (χ q) r) v) (hu : Core U.val q r 1)
    (hU : U ∈ solenoidalFields) (hj : Joint Y)
    (he : ∀ t, Represents O (rotate q (phase t) v) (Y t)) (t : ℝ) (x : P) :
    (curl (hj.dot t)).val x = -(curl (ℒ U (Y t))).val x := by
  have hw (s : ℝ) := hv.turn hr (phase_norm s)
  have hs := (he t).sol ho ((hw t).mono hz)
  by_cases hx : toTorus x ∈ toTorus '' O
  · obtain ⟨y,hy,heq⟩ := hx
    rw [scalar_congr _ heq.symm,scalar_congr (curl (ℒ U (Y t))) heq.symm,curl_mixed_at hU hs,
      TwoDisk.mixed_congr EventuallyEq.rfl ((he t).near ho.isOpen hy)]
    have hvort (s : ℝ) : planarCurl (Y s).val y = TwoDisk.turningCurl q v s y :=
      TwoDisk.curl_congr ((he s).near ho.isOpen hy)
    have hd := hj.curl t y
    rw [funext hvort] at hd
    have h := hd.unique (Passage.dt_deriv (TwoDisk.turningCurl_smooth hv.smooth q) t y)
    rw [hu.transport hv hr] at h
    rw [TwoDisk.mixed,hu.grad_zero hz (Set.eqOn_refl _ _) (hw t).inside,add_zero]
    exact h
  · rw [curl_mixed_at hU hs,mixed_zero ((he t).away hx),neg_zero]
    have hzero (s : ℝ) : planarCurl (Y s).val x = 0 := by
      rw [TwoDisk.curl_congr ((he s).away hx)]
      change (curl 0).val x = _
      rw [map_zero]
      rfl
    have hd := hj.curl t x
    rw [funext hzero] at hd
    exact hd.unique (hasDerivAt_const t 0)

theorem moving_equation (ho : Flat O) (hr : 0 < r) (hz : 𝔻 (χ q) r ⊆ O)
    (hv : Supported (𝔻 (χ q) r) v) (hu : Core U.val q r 1)
    (hU : U ∈ solenoidalFields) (hj : Joint Y)
    (he : ∀ t, Represents O (rotate q (phase t) v) (Y t)) (t : ℝ) :
    hj.dot t = -(ℒ U (Y t)) := by
  have hs (t : ℝ) := (he t).sol ho ((hv.turn hr (phase_norm t)).mono hz)
  have hm (t : ℝ) := (he t).mean ho ((hv.turn hr (phase_norm t)).mono hz)
  refine curl_ext (hj.sol hs t) (solenoidalFields.neg_mem (mixed_divergence _ _)) ?_ ?_
  · rw [hj.mean hm]
    change 0 = average (-ℒ U (Y t))
    rw [map_neg,show average (ℒ U (Y t)) = 0 from mixed_mean_zero U (Y t) hU (hs t),neg_zero]
  · intro x
    rw [map_neg]
    exact moving_curl ho hr hz hv hu hU hj he t x

theorem rotation_path (ho : Flat O) (hr : 0 < r) (hz : 𝔻 (χ q) r ⊆ O)
    (hv : Supported (𝔻 (χ q) r) v) (hu : Core U.val q r 1)
    (hU : U ∈ solenoidalFields) (hm : physicalMean U = 0) (hs : Steady v)
    (hj : Joint Y) (he : ∀ t, Represents O (rotate q (phase t) v) (Y t)) :
    Entire (B U) (fun t => U + Y t) := by
  have hw (t : ℝ) := (hv.turn hr (phase_norm t)).mono hz
  have hY (t : ℝ) := (he t).sol ho (hw t)
  refine ⟨B_sol _,B_mean hU,fun t => solenoidalFields.add_mem hU (hY t),?_,?_⟩
  · intro t
    change average (U + Y t) = 0
    rw [map_add,show average U = 0 from hm,show average (Y t) = 0 from (he t).mean ho (hw t),add_zero]
  · intro n t
    have hb := (he t).steady ho.isOpen (hY t) (hs.rotate hv.smooth (phase_norm _) _)
    have hd := (hj.deriv n t).const_add (realize n U)
    rw [moving_equation ho hr hz hv hu hU hj he] at hd
    simp only [B_sum,hb,add_zero,sub_add_cancel_left,map_add]
    exact hd

end Planar.TorusCriterion
