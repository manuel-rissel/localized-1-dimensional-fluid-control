module
public import SingleControl.CalibrationTerminal
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseUniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Signed packet balance and the kinetic work estimate

The slot records carry timing data only. The full signed flux R includes
the nonzero-mean drift and is retained throughout the equation. -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

structure Grid (dom : Domain Ω Γ) (T Δ γ h β C : ℝ) (p : ι → Slot)
    (Z : ℝ → (Scalar Ω)) (l : VelocityInterpolation Ω K)
    (G : Load Ω T) (u : V Ω T) where
  U : ℝ → H Ω
  tangent : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω
  agrees : ∀ᵐ t ∂time T, val Ω (u t) = U t
  S : ι → ℝ
  R : ι → ℝ → H Ω
  old : ι → (Scalar Ω)
  moved : ι → (Scalar Ω)
  incoming : ι → (Scalar Ω)
  nn : 0 ≤ C
  packed : Packed T Δ p
  schedule : History.Started Finset.univ (begins p) (ends p) γ h T
  step : C*h ≤ 1
  radius : ∀ i, (p i).r ≤ C*h
  mass : ∀ i, (p i).bound ≤ C*h
  nonneg : ∀ i, 0 ≤ S i
  sample : ∀ i, h*(1+S i)^2 ≤ β*(h + ∫ r in History.pre (begins p) γ h i, ‖Z r‖^2)
  samples : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖Z t‖ ≤ S i
  square : SquareField p R
  first : ∀ i, (∫ r in Flux.times (p i).stop (p i).r, ‖R i r‖) ≤ 2*C^2*h*(1+S i)
  displacement : ∀ i, ‖recover dom (moved i-old i)‖ ≤ C*h*S i
  packet : ∀ i, PhysicalBounds dom (p i).r C (incoming i)
  outgoing : ∀ i, U (ends p i) = recover dom (moved i + incoming i)
  contracted : ∀ i, ‖moved i‖ ≤ S i
  represents : ∀ᵐ t ∂time T, val Ω (u t) = recover dom (Z t)
  bounded : ∃ L : ℝ, ∀ᵐ t ∂time T, ‖recover dom (Z t)‖ ≤ L
  equation : ∀ z : X Ω, CoefficientLaw T
    (fun t => ⟪U t,val Ω z⟫_ℝ) (fun t => rhs l 1 u G t z)
    p R (testGradient z)
    (jumpPair dom old moved incoming (curl Ω z))


namespace Grid
variable {dom : Domain Ω Γ} {Z : ℝ → (Scalar Ω)} {l : VelocityInterpolation Ω K}
  {G : Load Ω T} {u : V Ω T}
  (q : Grid dom T Δ γ h β C p Z l G u)


def increment (i : ι) := recover dom (q.moved i + q.incoming i) - recover dom (q.old i)

include q

theorem curl_rep : ∀ᵐ t ∂time T, curl Ω (u t) = Z t := by
  filter_upwards [q.represents] with t ht
  have hz : u t = reconstruction dom.curl_bijective (Z t) := val_injective dom.isOpen ht
  rw [hz,curl_reconstruction]

theorem measurable : AEStronglyMeasurable Z (time T) :=
  ((curl Ω).comp_memLp' (Lp.memLp u)).aestronglyMeasurable.congr q.curl_rep

theorem dual : MemLp (rhs l 1 u G) 2 (time T) := by
  obtain ⟨D,hD⟩ := q.bounded
  apply MemLp.add _ (Lp.memLp G)
  apply velocityRHS_memLp l 1 (Lp.memLp u) MemLp.zero (E := D)
  filter_upwards [q.represents,hD] with t ht hb
  rwa [ht]


theorem balance : JumpLaw T u (pulseRate (rhs l 1 u G) p q.R)
    q.U (ends p) q.increment := by
  have hs (w : (Scalar Ω)) : recover dom w ∈ Solenoidal Ω :=
    val_mem Ω (reconstruction dom.curl_bijective w)
  refine pulse_jump_law q.packed q.dual q.square (Lp.memLp u) q.tangent
    (fun _ => (Solenoidal Ω).sub_mem (hs _) (hs _)) (q.agrees.mono (fun _ h => h.symm)) ?_
  intro z
  have he : recover dom (curl Ω z) = val Ω z := by
    change val Ω (reconstruction dom.curl_bijective (curl Ω z)) = _
    rw [reconstruction_curl]
  have h : jumpPair dom q.old q.moved q.incoming (curl Ω z) =
      (fun i => ⟪q.increment i,val Ω z⟫_ℝ) := by
    funext i
    rw [jumpPair,he]
    rfl
  rw [← h]
  exact q.equation z

theorem sample_energy (i : ι) : h*(1+q.S i)^2 ≤
    β*(h + ∫ r in History.pre (begins p) γ h i, ‖curl Ω (u r)‖^2) := by
  have hv := Finset.mem_univ i
  have hs : History.pre (begins p) γ h i ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (q.schedule.first i hv) (q.schedule.started i hv))
  have he : (∫ r in History.pre (begins p) γ h i, ‖curl Ω (u r)‖^2) =
      ∫ r in History.pre (begins p) γ h i, ‖Z r‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs q.curl_rep] with r hr
    rw [hr]
  rw [he]
  exact q.sample i

theorem work_jump (i : ι) (m : ℝ) (hm : 0 ≤ m) (hu : ‖q.U (ends p i)‖ ≤ m) :
    max (jumpWork (ends p) q.increment q.U i) 0 ≤
      jumpFactor Ω C*(h*((1+q.S i)*m+(1+q.S i)+1+h*(1+q.S i)^2)) := by
  rw [q.outgoing] at hu
  rw [jumpWork,q.outgoing,increment,sub_sub_cancel]
  exact (q.packet i).outgoing q.schedule.step.le (q.nonneg i) hm
    (q.radius i) (q.contracted i) (q.displacement i) hu

omit q in
theorem kinetic {B : V Ω T →L[ℝ] Load Ω T} {F : Load Ω T} (a : Grid dom T Δ γ h β C p Z l (F+B u) u) :
    Kinetic γ h β C p a.S l B F u a.R a.U a.increment :=
  ⟨a.schedule,a.nn,a.nonneg,a.sample_energy,a.square,a.first,a.work_jump,a.balance⟩

end Grid

end SingleControl.Calibration
