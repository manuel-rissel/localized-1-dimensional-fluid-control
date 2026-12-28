module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Duality

/-! # Pulling back an arbitrary local test from the torus -/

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

theorem Flat.indicator_support (ho : Flat O) (hi : closure K ⊆ O)
    (hs : supportedIn U (toTorus '' K)) : tsupport (O.indicator U.val) ⊆ K := by
  have h (x : P) (hx : O.indicator U.val x ≠ 0) : x ∈ K ∧ toTorus x ∈ tsupport (onTorus U) := by
    have hm : x ∈ O  := Classical.byContradiction fun he => hx (indicator_of_notMem he _)
    rw [indicator_of_mem hm] at hx
    have h' : toTorus x ∈ tsupport (onTorus U) := subset_tsupport _ hx
    obtain ⟨p,hp,he⟩ := hs h'
    exact ⟨ho.inj (hi (subset_closure hp)) hm he ▸ hp,h'⟩
  have hs₁ : tsupport (O.indicator U.val) ⊆ closure K :=
    closure_mono fun x hx => (h x hx).1
  have hs₂ : tsupport (O.indicator U.val) ⊆ toTorus ⁻¹' tsupport (onTorus U) :=
    closure_minimal (fun x hx => (h x hx).2) ((isClosed_tsupport _).preimage toTorus_continuous)
  intro x hx
  obtain ⟨p,hp,he⟩ := hs (hs₂ hx)
  exact ho.inj (hi (subset_closure hp)) (hi (hs₁ hx)) he ▸ hp

theorem disk_compact (p : P) (hr : 0 < r) : IsCompact (closure (𝔻 p r)) := by
  have hc := (isCompact_closedBall (ℭ p) r).image (χ).continuous
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro x hx
  exact ⟨ℭ x,Metric.mem_closedBall.mpr ((Shifts.mem_disk hr).mp hx).le,(χ).apply_symm_apply x⟩

/-- Pull a smooth solenoidal field back from an embedded torus disk.
The support condition is on the quotient, with no lift assumed. -/
theorem Flat.unwrap (ho : Flat O) (hr : 0 < r) (hi : closure (𝔻 p r) ⊆ O)
    (hU : U ∈ solenoidalFields) (hs : supportedIn U (toTorus '' 𝔻 p r)) :
    ∃ u, Supported (𝔻 p r) u ∧ Represents O u U := by
  let u := O.indicator U.val
  have h := ho.indicator_support hi hs
  have hs' := (h.trans subset_closure).trans hi
  have hr' : Represents O u U :=
    ⟨fun _ hx => (indicator_of_mem hx _).symm,hs.trans (image_mono (subset_closure.trans hi))⟩
  have hz (x : P) (hx : x ∉ O) : u =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (hs' he))
  refine ⟨u,⟨?_,(disk_compact p hr).of_isClosed_subset (isClosed_tsupport _) (h.trans subset_closure),
    h,?_⟩,hr'⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact (smooth U).contDiffAt.congr_of_eventuallyEq (hr'.near ho.isOpen hx).symm
    · exact (contDiffAt_const (c := (0:P))).congr_of_eventuallyEq (hz x hx)
  · intro x
    by_cases hx : x ∈ O
    · have h₁ := (hr'.near ho.isOpen hx).symm
      have hd := ((smooth U).differentiable (by simp) x).hasFDerivAt
      rw [(TwoDisk.div_curl (hd.congr_of_eventuallyEq h₁)).1,← (TwoDisk.div_curl hd).1]
      exact hU x
    · have hd : HasFDerivAt u (0 : P →L[ℝ] P) x :=
        (hasFDerivAt_const (0:P) x).congr_of_eventuallyEq (hz x hx)
      rw [(TwoDisk.div_curl hd).1]
      simp

end Planar.TorusCriterion
