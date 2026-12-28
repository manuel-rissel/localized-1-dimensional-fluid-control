module

public import Planar.Linearised.Duhamel
public import Planar.Linearised.Support

/-! # Velocity evolution and the velocity Duhamel formula on the tangent H¹ space

Use curl to transfer the scalar integral equation. This proof works for
continuous sources. Identification with the differential momentum equation
requires the separate regularity and curl identities.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open MeasureTheory Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace ContDiff
variable {S : ℝ} {Ω Γ : Set Plane}
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
variable (dom : Domain Ω Γ) (F : Flow S (volume.restrict Ω)) (N : Perturbation S (Scalar Ω))
local notation "J" => reconstruction dom.curl_bijective
set_option maxHeartbeats 1600000

def velocity (t s : I) : X Ω →L[ℝ] X Ω :=
  (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (((F.transport.evolution N).op t s).comp (curl Ω))

theorem curl_velocity (t s : I) (v : X Ω) :
    curl Ω (velocity dom F N t s v) = F.transport.run N (curl Ω v) 0 (s,t) := by
  change curl Ω (J ((F.transport.evolution N).op t s (curl Ω v))) = _
  rw [curl_reconstruction,Kernel.evolution_apply]

theorem velocity_diagonal (s : I) (v : X Ω) : velocity dom F N s s v = v := by
  apply dom.curl_bijective.injective
  rw [curl_velocity]
  exact (F.transport.equation_A_17 N (curl Ω v) 0 s).initial F.laws

theorem velocity_cocycle (t r s : I) (v : X Ω) :
    velocity dom F N t r (velocity dom F N r s v) = velocity dom F N t s v := by
  apply dom.curl_bijective.injective
  rw [curl_velocity,curl_velocity,curl_velocity,Kernel.run_restart F.laws]

theorem velocity_inverse (s t : I) (v : X Ω) :
    velocity dom F N s t (velocity dom F N t s v) = v := by
  rw [velocity_cocycle,velocity_diagonal]

theorem velocity_strong : Continuous (fun p : (I × I) × X Ω =>
    velocity dom F N p.1.1 p.1.2 p.2) :=
  (reconstruction dom.curl_bijective).continuous.comp ((F.transport.evolution N).strong.comp
    (continuous_fst.prodMk ((curl Ω).continuous.comp continuous_snd)))

def curlSource (G : C(I,X Ω)) : C(I,Scalar Ω) :=
  ⟨fun t => curl Ω (G t),(curl Ω).continuous.comp G.continuous⟩

theorem velocity_duhamel (v : X Ω) (G : C(I,X Ω)) (s t : I) :
    J (F.transport.run N (curl Ω v) (curlSource G) (s,t)) =
      velocity dom F N t s v +
        ∫ r in (s:ℝ)..(t:ℝ), velocity dom F N t (F.transport.clip r) (G (F.transport.clip r)) := by
  rw [Kernel.duhamel,map_add]
  have hi := ((F.transport.evolution N).carry_continuous t (curlSource G).continuous).intervalIntegrable
    (μ := volume) s t
  rw [show J (∫ r in (s:ℝ)..(t:ℝ), (F.transport.evolution N).carry t (curlSource G) r) = _ from ((reconstruction dom.curl_bijective).toContinuousLinearMap.intervalIntegral_comp_comm hi).symm]
  rfl

end Planar.Linearised.Wall
