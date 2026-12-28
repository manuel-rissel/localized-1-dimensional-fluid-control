module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionPairing
public import ControlFoundations.DistributionTranspose
public import ControlFoundations.DistributionCancelIntegral
public import ControlFoundations.DistributionFixed

/-!
# The transposed scalar equation on the annihilator

Choose any signed time a and evolve with the scaled velocity aY for
0 ≤ r ≤ 1. The two local slopes and the intercept are determined from
three fixed compact tests. They are constant on this entire interval.
The transposed Euler generator thus reduces to the transport of the
gradient after subtraction of this one fixed slope.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionEquation
open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace PhysicalControlMomentum
open LocalizedProjectedSpanning (Source)
open AdjointScalar AdjointMean AdjointStable AdjointTests AdjointPush
open DistributionCancel DistributionAffine DistributionTranspose DistributionPairing
open DistributionSkew (product)
open GlobalVectorCalculus (quarterTurn)
open KillingRigidity (localTests)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- Any admissible velocity with localized curl, including velocities
which have nonlocal support. -/
structure Direction (ω : Set Torus) (A : Submodule ℝ (Sobolev (m:ℝ))) where
  field : SmoothField
  sol : field ∈ solenoidalFields
  mean_zero : physicalMean field = 0
  localized : scalarSupport (curl field) ⊆ ω
  available : realize m field ∈ A
  quadratic : PhysicalQuadratic.selfConvection m field (smooth _) (periodic _) ∈ A

def projected (hloc : SmoothFamily.LocalForcingAvailable m A ω) (s : Source ω) :
    Direction ω A where
  field := lerayField (source s)
  sol := lerayField_divergence _
  mean_zero := (lerayField_mean _).trans (source_mean s)
  localized := by rw [curl_leray]; exact (DistributionSkew.scalarSupport_curl _).trans (source_support s)
  available := source_mem hloc s
  quadratic := AdjointSpatial.self_mem hloc _ (source_support s)

def Y (s : Direction ω A) : SmoothField := s.field

theorem div (s : Direction ω A) : Y s ∈ solenoidalFields := s.sol

theorem mean_scale (s : Direction ω A) (a : ℝ) : physicalMean (a • Y s : SmoothField) = 0 := by
  have hm : average (Y s) = 0 := s.mean_zero
  change average _ = 0
  rw [map_smul,hm,smul_zero]

theorem support_scale (s : Direction ω A) (a : ℝ) :
    scalarSupport (curl (a • Y s)) ⊆ ω := by
  rw [map_smul]
  refine Subset.trans ?_ s.localized
  change AdjointSpatial.support (encode (a • curl (Y s))) ⊆ AdjointSpatial.support (encode (curl (Y s)))
  rw [map_smul]
  apply closure_mono
  intro q hq
  obtain ⟨p,rfl⟩ := LocalTorusForcing.toTorus_surjective q
  intro he
  apply hq
  change a • ((encode (curl (Y s)) : (ℝ × ℝ) → (ℝ × ℝ)) p) = 0
  change ((encode (curl (Y s)) : (ℝ × ℝ) → (ℝ × ℝ)) p) = 0 at he
  rw [he,smul_zero]

theorem scaled (s : Direction ω A) (a : ℝ) : a • Y s ∈ solenoidalFields :=
  solenoidalFields.smul_mem a (div s)

abbrev dual (s : Direction ω A) (a : ℝ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) :=
  adjoint m _ (scaled s a) L

abbrev evolve (s : Direction ω A) (a : ℝ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) :=
  path m _ (scaled s a) L

variable (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (s : Direction ω A) (a : ℝ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (hL : Kills A L)

include h hzero hL in
theorem annihilates (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : Kills A (dual s a L r) := by
  intro F hF ha
  rw [dual,adjoint_apply _ _ _ _ _ hr F hF]
  exact hL _ (AdjointEvolution.S_solenoidal _ _ _ _)
    (on_interval h hzero _ (scaled s a) (scaled_convection _ _ s.quadratic)
      (scaled_realize _ _ s.available) F hF ha r hr)

include h hzero hloc hL in
theorem local_form (d : NormalizedLocalizedBump.Data ω)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    Local ω (evolve s a L r) (ell d m (dual s a L r)) :=
  local_curl hloc d (annihilates h hzero s a L hL r hr)

include h hzero hloc hL in
theorem cancellation (d : NormalizedLocalizedBump.Data ω)
    (q : scalars) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => evolve s a L u q)
      (-evolve s a L r (transport (a • Y s) q) -
        DistributionAffine.slope (ell d m (dual s a L r))
          (physicalMean (product q (a • Y s)))) (Icc 0 1) r := by
  have hd := adjoint_equation (a • Y s) (scaled s a)
    (mean_scale s a)
    (support_scale s a)
    (local_form h hzero hloc s a L hL d r hr) q
    (path_derivWithin m _ (scaled s a) L q r hr)
  rw [← covector_product] at hd
  exact hd

include h hzero hloc hL in
theorem local_derivative_zero (d : NormalizedLocalizedBump.Data ω)
    (q : scalars) (hq : scalarSupport q ⊆ ω) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => evolve s a L u q) 0 (Icc 0 1) r := by
  have hd := cancellation h hzero hloc s a L hL d q r hr
  have hz := gradient_local (local_form h hzero hloc s a L hL d r hr)
    (product q (a • Y s)) ((DistributionSkew.support_product _ _).trans hq)
  change -evolve s a L r (transport (a • Y s) q) = _ at hz
  rw [hz,sub_self] at hd
  exact hd

include h hzero hloc hL in
theorem fixed_affine (d : NormalizedLocalizedBump.Data ω)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hc : IsPreconnected O) (hne : O.Nonempty)
    (hsub : LocalTorusForcing.toTorus '' O ⊆ ω) :
    ∃ c : ℝ, ∀ r ∈ Icc (0:ℝ) 1, ell d m (dual s a L r) = ell d m L ∧
    ∀ φ : localTests O, evolve s a L r (per O φ) =
      ∫ x, (c + DistributionAffine.slope (ell d m L) x) *
        (φ : SchwartzMap (ℝ × ℝ) ℝ) x := by
  obtain ⟨c,hc'⟩ := DistributionMoments.fixed hO hc hne hsub
    (evolve s a L) (fun r => ell d m (dual s a L r))
    (local_form h hzero hloc s a L hL d)
    (fun φ => local_derivative_zero h hzero hloc s a L hL d _
      ((per_support _ φ).trans hsub))
  have hi : ell d m (dual s a L 0) = ell d m L :=
    congrArg (fun P : scalars →ₗ[ℝ] ℝ => P.comp (curl.comp (bump d)))
      (path_initial m _ (scaled s a) L)
  rw [hi] at hc'
  exact ⟨c,hc'⟩

include h hzero hloc hL in
theorem fixed_slope (d : NormalizedLocalizedBump.Data ω) (ho : IsOpen ω)
    (hne : ω.Nonempty) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ell d m (dual s a L r) = ell d m L := by
  obtain ⟨_,hO,hc,hn,hs⟩ := inside ho hne
  obtain ⟨_,he⟩ := fixed_affine h hzero hloc s a L hL d hO hc hn hs
  exact (he r hr).1

end ControlFoundations.DistributionEquation
