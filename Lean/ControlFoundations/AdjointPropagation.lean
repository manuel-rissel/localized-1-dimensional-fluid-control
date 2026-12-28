module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothCurlSeparation
public import ControlFoundations.DistributionGlobal
public import ControlFoundations.AdjointScalar

/-!
# The global vorticity proposition

The adjoint scalar is normalized by Biot–Savart, which discards the
constant mode. Its derivative pairs with a rotated test through curl.
Annihilation on the local region fixes the constant covector, and the
scalar adjoint equation propagates it through the flow words.
Testing with both constant directions removes that covector on the torus.
The first lemmas record the fixed-order argument for comparison. The
global result used in controllability separates the smooth subspace in
its Fréchet topology, with an arbitrary distribution as annihilator.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointPropagation
open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace AutonomousVorticityEvolution
open AdjointTests AdjointStable AdjointMean AdjointScalar
open ForcedSpace Families PhysicalControlMomentum ForcedEvolution

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000
variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- The weak derivative is the same constant covector on the whole torus. -/
theorem constant_derivative (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (d : NormalizedLocalizedBump.Data ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (hL : ∀ y ∈ A, L y = 0) (F : SmoothField) :
    psi m L (curl F) = ell d m L (physicalMean F) := by
  have hp := DistributionGlobal.everywhere hA h hzero hloc ho hne d
    (DistributionCancel.rotate F) L (fun _ _ hF => hL _ hF)
  rw [DistributionPullback.residual,DistributionPullback.rotated] at hp
  exact sub_eq_zero.mp hp

theorem slope_zero (m : ℕ) (d : NormalizedLocalizedBump.Data ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ)
    (hc : ∀ F : SmoothField, psi m L (curl F) = ell d m L (physicalMean F)) :
    ell d m L = 0 := by
  apply LinearMap.ext
  intro a
  have he := hc (constantField a)
  rw [zero_constant,AutonomousVelocity.physicalMean_constant] at he
  exact he.symm

/-- A scalar adjoint functional normalized to vanish on constants is zero. -/
theorem annihilator_zero (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (hL : ∀ y ∈ A, L y = 0) : psi m L = 0 := by
  let d := NormalizedLocalizedBump.ofOpen ho hne
  have hc := constant_derivative hA h hzero ho hne hloc d L hL
  have hs := slope_zero m d L hc
  apply LinearMap.ext
  intro f
  have he := hc (velocity f)
  rw [hs,LinearMap.zero_apply,psi_curl,correctedField,velocity_mean,map_zero,sub_zero,
    realize_lerayField,projection_realize m _ (velocity_div f)] at he
  exact he

/-- All Biot–Savart velocities are available, by Hahn–Banach. -/
theorem biot_mem (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (f : scalars) : realize m (velocity f) ∈ A := by
  apply (Separation.mem_iff_all_annihilators_vanish A hA _).mpr
  intro L hL
  change psi m L f = 0
  rw [annihilator_zero hA h hzero ho hne hloc L hL,LinearMap.zero_apply]

/-- Exactly the smooth periodic scalars of mean zero are available curls. -/
theorem global_vorticity (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω) (f : scalars) :
    (∃ F : SmoothField, F ∈ solenoidalFields ∧ physicalMean F = 0 ∧
      realize m F ∈ A ∧ curl F = f) ↔ AdjointScalar.mean f = 0 :=
  SmoothCurlSeparation.global_vorticity hA h hzero ho hne hloc f

theorem all_directions (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (F : SmoothField) (hd : F ∈ solenoidalFields) (hz : physicalMean F = 0) :
    realize m F ∈ A := by
  obtain ⟨G,hG,hzG,ha,he⟩ :=
    (global_vorticity hA h hzero ho hne hloc (curl F)).mpr (mean_curl F)
  have hc := (corrected_eq_iff G F).mpr he
  have hr := congrArg (realize m) hc
  simp only [correctedField,hz,hzG,map_zero,sub_zero,realize_lerayField,
    projection_realize m _ hd,projection_realize m _ hG] at hr
  rwa [← hr]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- The whole compact family is generated in the closed space of
directions, with arbitrary continuous incoming velocities. -/
theorem relates (e : Evolution C(K,phase m)) (hid : ∀ U, e.Relates U U)
    (h : Preserves m (ambient e hid)) (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m (ambient e hid) ω)
    (b : C(K,phase m)) (W : C(K,PhysicalObservations.strong m)) :
    e.Relates b (b + ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction m) W) := by
  apply jump_relates e hid _ (fun p => (W p).property.1) _ b
  intro p
  change (W p).val ∈ ambient e hid
  obtain ⟨F,hF,hz,he⟩ := (PhysicalObservations.mem_strong_iff m _).mp (W p).property
  rw [← he]
  exact all_directions (isClosed_ambient _ _) h
    (fun z haz => (momentum_realize_zero_iff _ z).mp (momentum_zero haz)) ho hne hloc F hF hz

end ControlFoundations.AdjointPropagation
