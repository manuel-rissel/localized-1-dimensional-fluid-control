module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Chart

/-! # Curl and projected convection in a flat chart -/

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

open AdjointScalar (curl encode scalars)
open TwoDisk (conv)
open LinearizedVorticityOperator (mixed_divergence mixed_mean_zero)

theorem curl_mixed_at (hU : U ∈ solenoidalFields) (hV : V ∈ solenoidalFields) (x : P) :
    (curl (ℒ U V)).val x = TwoDisk.mixed U.val V.val x :=
  LinearizedVorticity.planarCurl_projectedMixedPhysical U V (smooth _) (smooth _)
    (periodic _) (periodic _) hU hV x

theorem curl_B_at (hU : U ∈ solenoidalFields) (x : P) :
    (curl (B U)).val x = conv U.val x := by
  rw [B,map_smul]
  change (2:ℝ)⁻¹ • (curl (ℒ U U)).val x = _
  rw [curl_mixed_at hU hU]
  unfold TwoDisk.mixed conv
  rw [← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

theorem scalar_congr (f : scalars) (h : toTorus x = toTorus z) : f.val x = f.val z :=
  congrArg Prod.fst (torus_congr (encode f) h)

theorem Represents.near (h : Represents O u U) (ho : IsOpen O) (hx : x ∈ O) :
    U.val =ᶠ[𝓝 x] u := (ho.eventually_mem hx).mono fun _ hy => h.eq hy

theorem Represents.away (h : Represents O u U) (hx : toTorus x ∉ toTorus '' O) :
    U.val =ᶠ[𝓝 x] 0 := by
  have hn : toTorus x ∉ tsupport (onTorus U) := fun he => hx (h.supp he)
  exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto (toTorus_continuous.tendsto x)

theorem Represents.sol (h : Represents O u U) (ho : Flat O) (hu : Supported O u) :
    U ∈ solenoidalFields := by rw [h.unique (ho.rep hu)]; exact wrap_sol _

theorem Represents.mean (h : Represents O u U) (ho : Flat O) (hu : Supported O u) :
    physicalMean U = 0 := by rw [h.unique (ho.rep hu)]; exact wrap_mean _

theorem curl_ext (hU : U ∈ solenoidalFields) (hV : V ∈ solenoidalFields)
    (hm : physicalMean U = physicalMean V)
    (he : ∀ x, (curl U).val x = (curl V).val x) : U = V :=
  SmoothVelocityHodge.eq_of_divergence_curl_mean U V hU hV he hm

theorem Represents.steady (h : Represents O u U) (ho : IsOpen O)
    (hU : U ∈ solenoidalFields) (hs : Steady u) : B U = 0 := by
  apply curl_ext (B_sol _) solenoidalFields.zero_mem
  · exact (B_mean hU).trans (map_zero AdjointMean.average).symm
  intro x
  rw [map_zero]
  by_cases hx : toTorus x ∈ toTorus '' O
  · obtain ⟨y,hy,he⟩ := hx
    rw [scalar_congr _ he.symm,curl_B_at hU,TwoDisk.conv_congr (h.near ho hy)]
    exact congrFun hs _
  · rw [curl_B_at hU,conv,(h.away hx).eq_of_nhds,Pi.zero_apply,map_zero]
    rfl

theorem scalar_of_chart (ho : Flat O) {F : scalars}
    (he : EqOn F.val f O) (hi : tsupport f ⊆ O)
    (hz : ∀ x, toTorus x ∉ toTorus '' O → F.val x = 0) :
    F.val = periodize 1 f := by
  funext x
  by_cases hx : toTorus x ∈ toTorus '' O
  · obtain ⟨y,hy,hxy⟩ := hx
    have hq : f y = periodize 1 f x := by
      rw [← ho.periodize_eq hi hy]
      obtain ⟨k,rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles _ _).mp hxy
      exact Periodization.periodize_shift ..
    exact (scalar_congr F hxy.symm).trans ((he hy).trans hq)
  · rw [hz _ hx,periodize]
    have he' (n : Lattice) : f (x+shift 1 n) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx ⟨_,hi h,toTorus_shift _ _⟩)
    simp only [he',finsum_zero]

theorem mixed_zero (hx : v =ᶠ[𝓝 x] 0) : TwoDisk.mixed u v x = 0 := by
  rw [TwoDisk.mixed_congr EventuallyEq.rfl hx]
  have h : planarCurl 0 = 0 := by
    funext y
    exact image_eq_zero_of_notMem_tsupport (fun h => by
      have hh := GlobalVectorCalculus.planarCurl_tsupport_subset _ h
      rw [tsupport_zero] at hh
      exact hh)
  simp [TwoDisk.mixed,h]

theorem mixed_support (u v : P → P) : tsupport (TwoDisk.mixed u v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra he
  exact hx (mixed_zero (notMem_tsupport_iff_eventuallyEq.mp he))

theorem chart_mixed (ho : Flat O) (h : Represents O u U) (h' : Represents O v V)
    (hU : U ∈ solenoidalFields) (hV : V ∈ solenoidalFields) (hi : tsupport v ⊆ O) :
    (curl (ℒ U V)).val = periodize 1 (TwoDisk.mixed u v) := by
  apply scalar_of_chart ho _ ((mixed_support u v).trans hi)
  · intro x hx
    rw [curl_mixed_at hU hV]
    exact mixed_zero (h'.away hx)
  · intro x hx
    rw [curl_mixed_at hU hV]
    exact TwoDisk.mixed_congr (h.near ho.isOpen hx) (h'.near ho.isOpen hx)

theorem B_sum (U V : SmoothField) : B (U+V) = B U + ℒ U V + B V := by
  apply RealSmoothSobolev.realize_injective 1
  rw [map_add,map_add,realize_B,realize_B,realize_B,LinearizedVorticityOperator.realize_mixed]
  exact PhysicalQuadratic.selfConvection_add 1 U V (smooth _) (smooth _) (periodic _) (periodic _)

theorem B_scale (U : SmoothField) (a : ℝ) : B (a • U) = a^2 • B U := by
  apply RealSmoothSobolev.realize_injective 1
  rw [map_smul,realize_B,realize_B]
  exact PhysicalQuadratic.selfConvection_smul 1 U (smooth _) (periodic _) a

end Planar.TorusCriterion
