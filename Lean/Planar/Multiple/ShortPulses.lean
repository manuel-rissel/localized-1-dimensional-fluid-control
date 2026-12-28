module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Multiple.Initial

/-! # Available velocities and short pulses -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

/-- The integral as a bounded functional on the vorticity space. -/
def integral (dom : Domain Ω Γ) : Scalar Ω →L[ℝ] ℝ :=
  innerSL ℝ (Four.scalar ⟨1,0,0,0⟩ dom)

theorem integral_eq (dom : Domain Ω Γ) (f : Scalar Ω) :
    integral dom f = ∫ x in Ω, f x := by
  let q : Four := ⟨1,0,0,0⟩
  change ⟪q.scalar dom,f⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coe_scalar dom] with x hx
  simp [hx,q,Four.eval]

/-- Smooth available directions with zero circulation, before closure. -/
def core (dom : Domain Ω Γ) (w : ι → X Ω) : Submodule ℝ (X Ω) :=
  universal w ⊓ ((TestSpace Ω) ⊓ (integral dom).ker).comap (curl Ω).toLinearMap

/-- The closed space A of available velocities. -/
def space (dom : Domain Ω Γ) (w : ι → X Ω) := (core dom w).topologicalClosure

/-- The associated space M of vorticities. -/
def curls (dom : Domain Ω Γ) (w : ι → X Ω) :=
  (space dom w).map (curl Ω).toLinearMap

variable {z : X Ω}

theorem mem_core (dom : Domain Ω Γ) :
    z ∈ core dom w ↔ Available w z ∧ curl Ω z ∈ TestSpace Ω ∧ circulation z = 0 := by
  rw [available_iff dom,circulation,← integral_eq dom]
  rfl

theorem space_le (dom : Domain Ω Γ) (w : ι → X Ω) : space dom w ≤ universal w :=
  fun _ hv => closure_minimal (s := (core dom w : Set (X Ω)))
    (fun _ h => h.1) (universal_closed w) hv

theorem space_available (dom : Domain Ω Γ) (hz : z ∈ space dom w) : Available w z :=
  available_of_universal dom (space_le dom w hz)

theorem curls_closed (dom : Domain Ω Γ) (w : ι → X Ω) :
    IsClosed (curls dom w : Set (Scalar Ω)) :=
  (reconstruction dom.curl_bijective).symm.toHomeomorph.isClosedMap _
    (core dom w).isClosed_topologicalClosure

theorem curls_mean (dom : Domain Ω Γ) (w : ι → X Ω) :
    curls dom w ≤ (integral dom).ker := by
  rintro f ⟨z,hz,rfl⟩
  exact closure_minimal (s := (core dom w : Set (X Ω)))
    (t := ⇑(curl Ω) ⁻¹' ((integral dom).ker : Set (Scalar Ω)))
    (fun _ h => h.2.2) ((integral dom).isClosed_ker.preimage (curl Ω).continuous) hz

/-- Availability of a single jump, including the entire span of the profiles. -/
theorem span_le (dom : Domain Ω Γ) (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (hm : ∀ i, circulation (w i) = 0) :
    Submodule.span ℝ (range w) ≤ space dom w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (core dom w).le_topologicalClosure ((mem_core dom).mpr
    ⟨available_of_universal dom (universal_mem i dom (hw i)),hw i,hm i⟩)

/-- Realization of a pulse program. The packet supplies a common compact
support, parameter-continuity of every derivative, and smoothness. -/
theorem finite_pulse_program [CompactSpace K] (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) {U V : C(K,X Ω)} (p : Seed.Program ν F (space dom w) 0 U T V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : C(K,X Ω)) (α : K → ι → ℝ → ℝ), dist V Z < ε ∧ Packet T α ∧
      ∀ k, ∃ a : EnergyVelocity Ω ν T (val Ω (U k)) (drive F w (α k)),
        val Ω (Z k) = a.U T := by
  obtain ⟨Z,⟨α,ha,hz⟩,he⟩ := Metric.mem_closure_iff.mp
    (finite_jumps dom hν hT hf (space_le dom w) p) ε hε
  exact ⟨Z,α,he,ha,hz⟩

end Planar.Interior.Multiple
