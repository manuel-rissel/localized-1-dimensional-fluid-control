module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothScalarComplete
public import ControlFoundations.SmoothScalarEquiv
public import ControlFoundations.DistributionGlobal
public import FlowAnalysis.PhysicalSobolevLowering

/-!
# Global vorticity by separation in the smooth scalar space

Start with an arbitrary continuous annihilator of the available smooth
vorticities. Its distribution order determines an auxiliary Sobolev order
for the transposed equation. The preimage of the velocity space there
has exactly the same smooth members, local forces and time-one invariance.
The propagated differential on the torus leaves only the constant mode.
Hahn–Banach on the smooth scalar space then gives all mean-free vorticities.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothCurlSeparation

open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace AutonomousVorticityEvolution
open PhysicalQuadratic PhysicalSobolevLowering
open AdjointStable AdjointScalar DistributionAction DistributionPairing DistributionScalarGroup
open scoped ControlFoundations.SmoothScalarTopology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 150000

variable {ω : Set Torus} {m n : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- Pull back the available velocity space along the Sobolev inclusion. -/
def lifted (A : Submodule ℝ (Sobolev (m:ℝ))) (hmn : m ≤ n) :
    Submodule ℝ (Sobolev (n:ℝ)) :=
  A.comap ((lowerNat m n hmn).restrictScalars ℝ).toLinearMap

theorem mem_lifted (hmn : m ≤ n) (v : Sobolev (n:ℝ)) :
    v ∈ lifted A hmn ↔ lowerNat m n hmn v ∈ A := by
  rw [lifted,Submodule.mem_comap]
  change (((lowerNat m n hmn).restrictScalars ℝ :
    Sobolev (n:ℝ) →ₗ[ℝ] Sobolev (m:ℝ)) v ∈ A) ↔ _
  rw [ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_restrictScalars']

theorem realize_mem_lifted (hmn : m ≤ n) (F : SmoothField) :
    realize n F ∈ lifted A hmn ↔ realize m F ∈ A := by
  rw [mem_lifted,lowerNat_realize]

theorem closed_lifted (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (hmn : m ≤ n) :
    IsClosed (lifted A hmn : Set (Sobolev (n:ℝ))) :=
  hA.preimage (lowerNat m n hmn).continuous

theorem preserves_lifted (h : Preserves m A) (hmn : m ≤ n) :
    Preserves n (lifted A hmn) := by
  intro Y W hY hB hYa hW hdiv hd hz
  rw [mem_lifted,lowerNat_selfConvection] at hB
  rw [realize_mem_lifted] at hYa hW ⊢
  exact h Y W hY hB hYa hW hdiv hd hz

theorem local_lifted (hloc : SmoothFamily.LocalForcingAvailable m A ω) (hmn : m ≤ n) :
    SmoothFamily.LocalForcingAvailable n (lifted A hmn) ω := by
  intro f hs hz
  rw [mem_lifted,lowerNat_projection,lowerNat_realize]
  exact hloc f hs hz

/-- Propagation yields zero slope: a periodic distribution has zero pairing
of its gradient with each constant vector field. -/
theorem propagated_curl (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (hL : Kills A L) (F : SmoothField) :
    psi m L (curl F) = 0 := by
  let d := NormalizedLocalizedBump.ofOpen ho hne
  have hc (G : SmoothField) : psi m L (curl G) = ell d m L (physicalMean G) := by
    have hp := DistributionGlobal.everywhere hA h hzero hloc ho hne d
      (DistributionCancel.rotate G) L hL
    rw [DistributionPullback.residual,DistributionPullback.rotated] at hp
    exact sub_eq_zero.mp hp
  have he := hc (constantField (physicalMean F))
  rw [zero_constant,AutonomousVelocity.physicalMean_constant] at he
  exact (hc F).trans he.symm

/-- An arbitrary continuous scalar annihilator is a constant distribution.
The order of the separating distribution need not be bounded by m. -/
theorem annihilator_constant (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (D : scalars →ₗ[ℝ] ℝ) (hD : Continuous D)
    (hann : ∀ ζ : scalars, AdjointScalar.mean ζ = 0 → realize m (velocity ζ) ∈ A → D ζ = 0)
    (q : scalars) : D q = D (DistributionScalarGroup.constant 1) * AdjointScalar.mean q := by
  obtain ⟨k,C,hC,hk⟩ := SmoothScalarTopology.order_of_continuous D hD
  have hord : OrderAtMost (k+m) D := by
    refine ⟨C,hC,fun f M hM hf => hk f M hM ?_⟩
    exact fun j hj => hf j (hj.trans (Nat.le_add_right k m))
  obtain ⟨L,hL⟩ := curl_extension (k+m) D hord
  have hmn : m ≤ k+m+3 := by omega
  have hz : ∀ z : SmoothField, realize (k+m+3) z ∈ lifted A hmn → physicalMean z = 0 :=
    fun z ha => hzero z ((realize_mem_lifted hmn z).mp ha)
  have hkill : Kills (lifted A hmn) L := by
    intro F hF ha
    rw [hL]
    apply hann (curl F) (mean_curl F)
    rw [velocity_curl,correctedField,hz F ha,map_zero,sub_zero,realize_lerayField,
      projection_realize m F hF]
    exact (realize_mem_lifted hmn F).mp ha
  have hp := propagated_curl (closed_lifted hA hmn) (preserves_lifted h hmn)
    hz ho hne (local_lifted hloc hmn) L hkill (velocity q)
  rw [psi_curl,correctedField,velocity_mean,map_zero,sub_zero,realize_lerayField,
    projection_realize _ _ (velocity_div q),hL] at hp
  have hc : curl (velocity q) = q - constant (AdjointScalar.mean q) := by
    apply Subtype.ext
    funext x
    exact curl_velocity q x
  have hm : constant (AdjointScalar.mean q) = AdjointScalar.mean q • DistributionScalarGroup.constant 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [hc,hm,map_sub,map_smul,smul_eq_mul,mul_comm (AdjointScalar.mean q)] at hp
  exact sub_eq_zero.mp hp

/-- The closed scalar subspace is the whole mean-zero hyperplane. -/
theorem global_vorticity (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω) (f : scalars) :
    (∃ F : SmoothField, F ∈ solenoidalFields ∧ physicalMean F = 0 ∧
      realize m F ∈ A ∧ curl F = f) ↔ AdjointScalar.mean f = 0 := by
  rw [← SmoothScalarTopology.mem_Z_iff_curl,SmoothScalarTopology.mem_Z]
  refine ⟨And.left,fun hf => ?_⟩
  apply (SmoothScalarTopology.mem_iff_continuous hA f).mpr
  intro D hD hann
  rw [annihilator_constant hA h hzero ho hne hloc D hD hann,hf,mul_zero]

end ControlFoundations.SmoothCurlSeparation
