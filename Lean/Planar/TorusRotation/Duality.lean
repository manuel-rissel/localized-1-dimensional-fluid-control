module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Isometry

/-! # A scalar density for torus observables tested on localized interactions -/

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

theorem recovered (ho : Flat O) (q : TestSpace O)
    (hu : U ∈ solenoidalFields) (hm : physicalMean U = 0)
    (he : (curl U).val = periodize 1 (representative O q)) :
    recover ho q = realize 1 U := by
  have h : curl U = periodicTest O q := Subtype.ext he
  have hv : U = velocity (curl U) :=
    velocity_unique _ _ hu hm (fun x => by rw [mean_curl,sub_zero]; rfl)
  change realize 1 (velocity (periodicTest O q)) = _
  rw [← h,← hv]

/-- Pulling a continuous functional back through zero-mean Biot–Savart
gives a locally integrable density on the chart. -/
theorem dual_density (ho : Flat O) (φ : H1 →L[ℝ] ℝ) :
    ∃ H : P → ℝ, LocallyIntegrable H volume ∧
      ∀ (U : SmoothField) (f : P → ℝ), U ∈ solenoidalFields → physicalMean U = 0 →
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O →
      (curl U).val = periodize 1 f → φ (realize 1 U) = ∫ x, H x * f x := by
  obtain ⟨Λ,hΛ,_⟩ := exists_extension_norm_eq (TestSpace O) (φ.comp (recover ho))
  let ψ := (InnerProductSpace.toDual ℝ (Vorticity O)).symm Λ
  have hψ : MemLp (O.indicator ⇑ψ) 2 volume :=
    (memLp_indicator_iff_restrict ho.isOpen.measurableSet).mpr (Lp.memLp ψ)
  refine ⟨_,hψ.locallyIntegrable (by norm_num),?_⟩
  intro U f hU hμ hf hc hi he
  have hm : MemLp f 2 (volume.restrict O) := hf.continuous.memLp_of_hasCompactSupport hc
  have hrep : LocalizedBoundary.Represents (hm.toLp f) f := ⟨hf,hc,hi,hm.coeFn_toLp.symm⟩
  let q : TestSpace O := ⟨hm.toLp f,f,hrep⟩
  have hq := recovered ho q hU hμ (by rw [(representative_represents q).unique hrep,he])
  have hh : ⟪ψ,q.val⟫_ℝ = φ (realize 1 U) := by
    rw [← hq]
    unfold ψ
    rw [InnerProductSpace.toDual_symm_apply,hΛ]
    rfl
  rw [← hh,L2.inner_def]
  simp_rw [← Set.indicator_mul_left O (⇑ψ) f]
  rw [integral_indicator ho.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  change ⟪ψ x,hm.toLp f x⟫_ℝ = _
  rw [Real.inner_apply,hx,mul_comm]

theorem mixed_smooth (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (TwoDisk.mixed u v) :=
  (((GlobalVectorCalculus.planarCurl_contDiff hv).fderiv_right (by simp)).clm_apply hu).add
    (((GlobalVectorCalculus.planarCurl_contDiff hu).fderiv_right (by simp)).clm_apply hv)

theorem mixed_density (ho : Flat O) (φ : H1 →L[ℝ] ℝ) :
    ∃ H : P → ℝ, LocallyIntegrable H volume ∧ ∀ (u v : P → P)
      (hu : Supported O u) (hv : Supported O v),
      φ (realize 1 (ℒ (wrap hu) (wrap hv))) = ∫ x, H x * TwoDisk.mixed u v x := by
  obtain ⟨H,hi,h⟩ := dual_density ho φ
  refine ⟨H,hi,?_⟩
  intro u v hu hv
  exact h _ _ (mixed_divergence _ _) (mixed_mean_zero _ _ (wrap_sol hu) (wrap_sol hv))
    (mixed_smooth hu.smooth hv.smooth)
    (hv.compact.of_isClosed_subset (isClosed_tsupport _) (mixed_support u v))
    ((mixed_support u v).trans hv.inside)
    (chart_mixed ho (ho.rep hu) (ho.rep hv) (wrap_sol hu) (wrap_sol hv) hv.inside)

end Planar.TorusCriterion
