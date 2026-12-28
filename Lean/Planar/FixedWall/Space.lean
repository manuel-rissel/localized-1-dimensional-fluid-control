module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedWall.Availability
public import Planar.Multiple.ShortPulses

/-!
# The spaces A and M of velocities and curls for fixed data

The closure defining A is taken only after imposing compact smooth
vorticity and zero integral. The ambient space of translations retains
the original body force on every subinterval.
-/

@[expose] public noncomputable section
namespace Planar.Interior.FixedWall
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
open Multiple (Windows family drive Packet)
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {z : X Ω}
set_option maxHeartbeats 1500000

open Multiple (integral integral_eq)

/-- The smooth core of available increments, before closure. -/
def core (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :
    Submodule ℝ (X Ω) :=
  translations ν T F w ⊓ ((TestSpace Ω) ⊓ (integral dom).ker).comap (curl Ω).toLinearMap

/-- Velocity space A. -/
def space (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :=
  (core dom ν T F w).topologicalClosure

/-- Vorticity space M. -/
def curls (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :=
  (space dom ν T F w).map (curl Ω).toLinearMap

theorem mem_core (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ) :
    z ∈ core dom ν T F w ↔
      Available ν T F w z ∧ curl Ω z ∈ TestSpace Ω ∧ circulation z = 0 := by
  rw [available_iff dom hν hf,circulation,← integral_eq dom]
  rfl

theorem space_closed (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :
    IsClosed (space dom ν T F w : Set (X Ω)) :=
  (core dom ν T F w).isClosed_topologicalClosure

theorem space_le (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :
    space dom ν T F w ≤ translations ν T F w :=
  fun _ hv => closure_minimal (s := (core dom ν T F w : Set (X Ω)))
    (fun _ h => h.1) (translations_closed ν T F w) hv

theorem space_available (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hz : z ∈ space dom ν T F w) : Available ν T F w z :=
  available_of_translations dom hν hf (space_le dom ν T F w hz)

/-- The space for simultaneous availability is contained in the one for
any individual force, viscosity and horizon. -/
theorem universal_space_le (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Multiple.space dom w ≤ space dom ν T F w := by
  intro v hv
  exact closure_minimal (s := (Multiple.core dom w : Set (X Ω)))
    (fun _ h => (core dom ν T F w).le_topologicalClosure ⟨universal_le hν hf h.1,h.2⟩)
    (space_closed dom ν T F w) hv

theorem curls_closed (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :
    IsClosed (curls dom ν T F w : Set (Scalar Ω)) :=
  (reconstruction dom.curl_bijective).symm.toHomeomorph.isClosedMap _
    (space_closed dom ν T F w)

theorem curls_mean (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :
    curls dom ν T F w ≤ (integral dom).ker := by
  rintro f ⟨v,hv,rfl⟩
  exact closure_minimal (s := (core dom ν T F w : Set (X Ω)))
    (t := ⇑(curl Ω) ⁻¹' ((integral dom).ker : Set (Scalar Ω)))
    (fun _ h => h.2.2) ((integral dom).isClosed_ker.preimage (curl Ω).continuous) hv

theorem space_circulation (dom : Domain Ω Γ) (hz : z ∈ space dom ν T F w) :
    circulation z = 0 := by
  rw [circulation,← integral_eq dom]
  exact curls_mean dom ν T F w ⟨z,hz,rfl⟩

theorem mem_core_iff (dom : Domain Ω Γ) :
    z ∈ core dom ν T F w ↔ z ∈ space dom ν T F w ∧ curl Ω z ∈ TestSpace Ω := by
  refine ⟨fun h => ⟨(core dom ν T F w).le_topologicalClosure h,h.2.1⟩,?_⟩
  rintro ⟨hz,ht⟩
  exact ⟨space_le dom ν T F w hz,ht,curls_mean dom ν T F w ⟨z,hz,rfl⟩⟩

/-- Direct availability of the full span. -/
theorem span_le (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω) (hm : ∀ i, circulation (w i) = 0) :
    Submodule.span ℝ (range w) ≤ space dom ν T F w :=
  (Multiple.span_le dom hw hm).trans (universal_space_le dom hν hf)

/-- Smooth solenoidal actuators with compact support in the physical domain. -/
def Profiles (w : ι → X Ω) : Prop :=
  ∀ i, ∃ φ : Plane → Vec, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    (∀ x, divergence φ x = 0) ∧ ⇑(val Ω (w i)) =ᵐ[volume.restrict Ω] φ

omit [Fintype ι] in
theorem Profiles.tests (hw : Profiles w) (dom : Domain Ω Γ) (i : ι) :
    curl Ω (w i) ∈ TestSpace Ω ∧ circulation (w i) = 0 := by
  obtain ⟨φ,hφ,hc,hs,hd,he⟩ := hw i
  obtain ⟨v,hv,hm⟩ := compact_jet dom hφ hc hs hd
  have hz : w i = v := val_injective dom.isOpen (Lp.ext (he.trans hv.symm))
  exact ⟨Seed.curl_test_mem dom hφ hc hs hd he,by rw [hz,hm]⟩

/-- The hypotheses on the actuators themselves imply H ⊆ A. -/
theorem profiles_le (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : Profiles w) : Submodule.span ℝ (range w) ≤ space dom ν T F w :=
  span_le dom hν hf (fun i => (hw.tests dom i).1) (fun i => (hw.tests dom i).2)

end Planar.Interior.FixedWall
