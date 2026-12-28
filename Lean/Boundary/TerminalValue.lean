module
public import Boundary.PositiveCurl
public import Boundary.IntervalForce

/-!
# Strong terminal velocities

After any positive time the velocity is recovered from the continuous
vorticity by the inverse curl. Uniqueness therefore determines a terminal
velocity in the strong space for each duration and initial datum.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

namespace Spatial

/-- Lift a velocity to a tangent jet whenever one exists. -/
def strongValue (Ω : Set Plane) (v : H Ω) : X Ω :=
  open Classical in
  if hv : ∃ u : X Ω, val Ω u = v then hv.choose else 0

theorem val_strongValue {Ω : Set Plane} {v : H Ω} (hv : ∃ u : X Ω, val Ω u = v) :
    val Ω (strongValue Ω v) = v := by
  rw [strongValue, dite_eq_left hv]
  exact hv.choose_spec

end Spatial

variable {Ω Γ : Set Plane} {ν T Δ : ℝ} {x : H Ω} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace EnergyVelocity

theorem strong_value (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (he : StrongEvolution Ω ν) (hf : MemLp F 2 τ) (s : ℝ) (hs : s ∈ Ioc 0 T) :
    val Ω (strongValue Ω (a.U s)) = a.U s := by
  obtain ⟨p⟩ := a.positive h he hf hs
  exact val_strongValue (p.strong s ⟨le_rfl,hs.2⟩)

theorem strong_continuous (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (he : StrongEvolution Ω ν) (hf : MemLp F 2 τ) :
    ContinuousOn (fun s => strongValue Ω (a.U s)) (Ioc 0 T) := by
  intro s hs
  have hr := half_lt_self hs.1
  obtain ⟨p⟩ := a.positive h he hf (show s/2 ∈ Ioc 0 T from
    ⟨half_pos hs.1,hr.le.trans hs.2⟩)
  have hc : ContinuousOn (fun t => strongValue Ω (a.U t)) (Icc (s/2) T) := by
    refine ((reconstruction h.curl_bijective).continuous.comp_continuousOn p.continuous).congr ?_
    intro t ht
    have hv := p.value t ht _ (val_strongValue (p.strong t ht))
    exact (reconstruction_curl h.curl_bijective _).symm.trans
      (congrArg (reconstruction h.curl_bijective) hv)
  apply (hc s ⟨hr.le,hs.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr), self_mem_nhdsWithin] with t ht ht'
  exact ⟨ht.le,ht'.2⟩

theorem strong_agrees (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (he : StrongEvolution Ω ν) (hf : MemLp F 2 τ) :
    (fun s => strongValue Ω (a.U s)) =ᵐ[volume.restrict (Ioo 0 T)] a.w := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self a.agrees] with s hs ha
  exact val_injective h.isOpen ((a.strong_value h he hf s (Ioo_subset_Ioc_self hs)).trans ha)

end EnergyVelocity

theorem Domain.terminal_values (h : Domain Ω Γ) (hν : 0 < ν) (he : StrongEvolution Ω ν)
    (hT : Δ < T) (hf : MemLp F 2 τ) :
    ∃ S : ℝ → Solenoidal Ω → X Ω, ∀ d ∈ Ioo 0 Δ, ∀ x : Solenoidal Ω,
      ∀ a : EnergyVelocity Ω ν d x.val (fun t => F (T-d+t)), val Ω (S d x) = a.U d := by
  have hv (d : ℝ) (x : Solenoidal Ω) : ∃ v : X Ω, d ∈ Ioo 0 Δ →
      ∀ a : EnergyVelocity Ω ν d x.val (fun t => F (T-d+t)), val Ω v = a.U d := by
    by_cases hd : d ∈ Ioo 0 Δ
    · have hf' := Free.shift_force hf hd.1.le (hd.2.trans hT).le
      obtain ⟨b⟩ := h.exists_energy_velocity hd.1 hν x.val x.property _ hf'
      refine ⟨strongValue Ω (b.U d),fun _ a => ?_⟩
      exact (b.strong_value h he hf' d ⟨hd.1,le_rfl⟩).trans
        ((b.unique a h hν hf').1 (show d ∈ Icc 0 d from ⟨hd.1.le,le_rfl⟩))
    · exact ⟨0,fun hd' => (hd hd').elim⟩
  exact ⟨fun d x => (hv d x).choose,fun d hd x => (hv d x).choose_spec hd⟩

end LocalizedBoundary
