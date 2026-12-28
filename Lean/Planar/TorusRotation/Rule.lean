module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.TransportLaw

/-! # The torus rotation rule and its restriction to chart representatives -/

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

theorem unit_turn (ho : Flat O) (hr : 0 < r) (hz : 𝔻 (χ q) r ⊆ O)
    (hv : Supported (𝔻 (χ q) r) v) (hu : Core U.val q r 1)
    (hU : U ∈ solenoidalFields) (hm : physicalMean U = 0) (hs : Steady v) (hd : Separates v q)
    (hc : IsClosed (A : Set H1)) (hret : Returns A) (hb : realize 1 (B U) ∈ A)
    (hw : realize 1 (U + wrap (hv.mono hz)) ∈ A) (hα : ‖α‖ = 1) :
    realize 1 (U + wrap ((hv.turn hr hα).mono hz)) ∈ A := by
  obtain ⟨Y,hj,he⟩ := moving ho hr hz hv
  have hy := rotation_path ho hr hz hv hu hU hm hs hj he
  have hp : Function.Periodic (fun t => U + Y t) (2*π) := by
    intro t
    have h := he (t+2*π)
    rw [periodic_phase] at h
    exact congrArg (U + ·) (h.unique (he t))
  have h₀ : realize 1 (U + Y 0) ∈ A := by
    have h := he 0
    rw [phase_zero,TwoDisk.rotate_one] at h
    rwa [h.unique (ho.rep (hv.mono hz))]
  obtain ⟨a,b,hab,hi,hsep⟩ := hd.interval hv.compact
  have hshift (s : ℝ) (h : s ∈ Ioo a b) : SteadyShift (fun t => U + Y t) s := by
    intro t
    have hD := (he (t-s)).sub (he t)
    have hsol := ((hv.turn hr (phase_norm (t-s))).sub (hv.turn hr (phase_norm t))).mono hz
    simp only [add_sub_add_left_eq_sub]
    exact hD.steady ho.isOpen (hD.sol ho hsol) (TwoDisk.shifted_steady hv.smooth hs (hsep s h) t)
  have h := periodic_return_rule hy hc hret (by positivity) hp h₀ hb hab hi hshift α.arg
  have ha := he α.arg
  rw [phase_arg hα] at ha
  rwa [← ha.unique (ho.rep ((hv.turn hr hα).mono hz))]

theorem wrap_smul (h : Supported O u) (a : ℝ) :
    wrap (h.smul a) = a • wrap h := by
  apply Subtype.ext
  exact CoreProfileExpansion.periodizeVector_smul 1 u a

/-- Corollary 4.5 on the torus. Only the rotating part needs to be
supported in the chart. The basic flow can be any smooth zero-mean field
satisfying the rigid-core and membership assumptions. -/
theorem local_rotation_rule (ho : Flat O) (hr : 0 < r) (hz : 𝔻 (χ q) r ⊆ O)
    (hv : Supported (𝔻 (χ q) r) v) (hu : Core U.val q r a) (ha : a ≠ 0)
    (hU : U ∈ solenoidalFields) (hm : physicalMean U = 0) (hs : Steady v) (hd : Separates v q)
    (hc : IsClosed (A : Set H1)) (hret : Returns A) (hb : realize 1 (B U) ∈ A)
    (hw : realize 1 (U + wrap (hv.mono hz)) ∈ A) (hα : ‖α‖ = 1) :
    realize 1 (U + wrap ((hv.turn hr hα).mono hz)) ∈ A := by
  have hU' := solenoidalFields.smul_mem a⁻¹ hU
  have hm' : physicalMean (a⁻¹ • U : SmoothField) = 0 := by
    change average (a⁻¹ • U) = 0
    rw [map_smul,show average U = 0 from hm,smul_zero]
  have hb' : realize 1 (B (a⁻¹ • U)) ∈ A := by rw [B_scale,map_smul]; exact A.smul_mem _ hb
  have hw' : realize 1 (a⁻¹ • U + wrap ((hv.smul a⁻¹).mono hz)) ∈ A := by
    rw [show wrap ((hv.smul a⁻¹).mono hz) = a⁻¹ • wrap (hv.mono hz) from wrap_smul _ _,
      ← smul_add,map_smul]
    exact A.smul_mem _ hw
  have h := unit_turn ho hr hz (hv.smul a⁻¹) (hu.unit ha) hU' hm' (hs.smul _) (hd.smul _)
    hc hret hb' hw' hα
  have he : wrap (((hv.smul a⁻¹).turn hr hα).mono hz) =
      a⁻¹ • wrap ((hv.turn hr hα).mono hz) := by
    have h₁ := ho.rep (((hv.smul a⁻¹).turn hr hα).mono hz)
    have h₂ := (ho.rep ((hv.turn hr hα).mono hz)).smul a⁻¹
    exact h₁.unique (by rw [TwoDisk.rotate_smul]; exact h₂)
  rw [he,← smul_add,map_smul] at h
  simpa only [smul_smul,mul_inv_cancel₀ ha,one_smul] using A.smul_mem a h

theorem chart_rotates (ho : Flat O) (hc : IsClosed (A : Set H1)) (hret : Returns A) :
    TwoDisk.Rotates O (chartSpace O A) := by
  intro u v q r a hu hsu hr hz hcore ha hv hs hd he α hα
  have h := ho.rep hu
  have h₁ := h.add (ho.rep (hv.mono hz))
  have h₂ := h.add (ho.rep ((hv.turn hr hα).mono hz))
  apply h₂.mem.mpr
  apply local_rotation_rule ho hr hz hv (hcore.congr (h.eq.mono hz)) ha (wrap_sol hu)
    (wrap_mean hu) hs hd hc hret _ (h₁.mem.mp he) hα
  rw [h.steady ho.isOpen (wrap_sol hu) hsu,map_zero]
  exact A.zero_mem

end Planar.TorusCriterion
