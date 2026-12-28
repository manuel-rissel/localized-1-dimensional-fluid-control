module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Unwrap

/-! # The torus form of the interaction lemma -/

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

open TwoDisk (relocate)
variable {C : P → P}

theorem interaction_pairing (ho : Flat O) (hint : ScalarForcing.MixedClosure (m := 1) A)
    {H : P → ℝ} {φ : H1 →L[ℝ] ℝ} (hφ : ∀ y ∈ A, φ y = 0)
    (he : ∀ (u v : P → P) (hu : Supported O u) (hv : Supported O v),
      φ (realize 1 (ℒ (wrap hu) (wrap hv))) = ∫ x, H x * TwoDisk.mixed u v x)
    (u v : P → P) (hu : Supported O u) (hv : Supported O v)
    (hs : Steady u) (hm : u ∈ chartSpace O A) (hm' : v ∈ chartSpace O A) :
    (∫ x, H x * TwoDisk.mixed u v x) = 0 := by
  rw [← he _ _ hu hv]
  apply hφ
  rw [LinearizedVorticityOperator.realize_mixed]
  apply hint _ _ (wrap_sol hu) (wrap_sol hv) _ ((ho.rep hu).mem.mp hm) ((ho.rep hv).mem.mp hm')
  rw [← realize_B,(ho.rep hu).steady ho.isOpen (wrap_sol hu) hs,map_zero]
  exact A.zero_mem

theorem chart_interactions (ho : Flat O) (hc : IsClosed (A : Set H1))
    (hint : ScalarForcing.MixedClosure (m := 1) A) (hr : 0 < r) (hrρ : r < ρ)
    (hp : 𝔻 p r ⊆ O) (hz : 𝔻 z (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p r) C) (hn : C ≠ 0) (hs : Steady C)
    (hd : Disjoint (tsupport C) (𝔻 z (4*ρ)))
    (ht : ∀ y ∈ 𝔻 z (3*ρ), relocate p y C - C ∈ chartSpace O A)
    (hu : Supported (𝔻 z (ρ-r)) u) (hv : Supported (𝔻 z (ρ-r)) v)
    (hU : Represents O u U) (hV : Represents O v V) :
    realize 1 (ℒ U V) ∈ A := by
  have hD := (TwoDisk.subdisk_same (sub_pos.mpr hrρ)
    (show ρ-r ≤ 4*ρ by linarith)).trans hz
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish A hc _).mpr
  intro φ hφ
  obtain ⟨H,hi,he⟩ := mixed_density ho φ
  obtain ⟨k,hk,hkc,hkn,hkb,hpair⟩ := TwoDisk.pairs_of_differences
    («P» := fun f => (∫ x, H x * f x) = 0) (interaction_pairing ho hint hφ he)
    hr hrρ hp hz hC hn hs hd ht
  rw [hU.unique (ho.rep (hu.mono hD)),hV.unique (ho.rep (hv.mono hD)),he]
  obtain ⟨f,hf,hfc,hfs,hf'⟩ := TwoDisk.stream hu.smooth hu.compact hu.sol (sub_pos.mpr hrρ) hu.inside
  obtain ⟨g,hg,hgc,hgs,hg'⟩ := TwoDisk.stream hv.smooth hv.compact hv.sol (sub_pos.mpr hrρ) hv.inside
  rw [← hf',← hg',TwoDisk.mixed_fields]
  exact TwoDisk.local_pairing hi hr hrρ hk hkc hkn hkb hpair hf hfc hfs hg hgc hgs

/-- The mixed interaction argument for all solenoidal velocity pairs supported in the smaller
torus disk. Its conclusion concerns the actual projected mixed term. -/
theorem mixed_local_interactions (ho : Flat O) (hc : IsClosed (A : Set H1))
    (hint : ScalarForcing.MixedClosure (m := 1) A) (hr : 0 < r) (hrρ : r < ρ)
    (hp : 𝔻 p r ⊆ O) (hz : 𝔻 z (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p r) C) (hn : C ≠ 0) (hs : Steady C)
    (hd : Disjoint (tsupport C) (𝔻 z (4*ρ)))
    (ht : ∀ y ∈ 𝔻 z (3*ρ), relocate p y C - C ∈ chartSpace O A)
    (hu : U ∈ solenoidalFields) (hv : V ∈ solenoidalFields)
    (hU : supportedIn U (toTorus '' 𝔻 z (ρ-r))) (hV : supportedIn V (toTorus '' 𝔻 z (ρ-r))) :
    realize 1 (ℒ U V) ∈ A := by
  have hD := (TwoDisk.closure_disk_small (sub_pos.mpr hrρ)
    (show ρ-r < 4*ρ by linarith)).trans hz
  obtain ⟨u,hu',he⟩ := ho.unwrap (sub_pos.mpr hrρ) hD hu hU
  obtain ⟨v,hv',he'⟩ := ho.unwrap (sub_pos.mpr hrρ) hD hv hV
  exact chart_interactions ho hc hint hr hrρ hp hz hC hn hs hd ht hu' hv' he he'

end Planar.TorusCriterion
