module
public import Boundary.FinalRegularity
public import Boundary.FreeSolution

/-!
# Forced Navier–Stokes evolution with homogeneous wall data

The velocity is continuous in the energy norm from time zero.
At positive times it has a continuous strong representative. For a
strong initial datum the continuity in the strong norm includes zero.
The force need only be square integrable in space and time.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem Domain.free_solution (h : Domain Ω Γ) (c : Chart Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (x : H Ω) (hx : x ∈ Solenoidal Ω) (F : ℝ → H Ω) (hf : MemLp F 2 τ) :
    ∃ s : Solution c ν T F (fun _ => 0) (fun _ => 0), s.U 0 = x ∧
      ∃ w : ℝ → X Ω, ContinuousOn w (Ioc 0 T) ∧
        ∀ t ∈ Ioc 0 T, val Ω (w t) = s.U t := by
  obtain ⟨a⟩ := h.exists_energy_velocity hT hν x hx F hf
  have he := h.strong_evolution hν
  obtain ⟨s,hs⟩ := a.solution h he hf c
  refine ⟨s,(congrFun hs 0).trans a.initial,fun t => strongValue Ω (a.U t),
    a.strong_continuous h he hf,?_⟩
  rw [hs]
  exact a.strong_value h he hf

theorem Domain.strong_solution (h : Domain Ω Γ) (c : Chart Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (x : X Ω) (F : ℝ → H Ω) (hf : MemLp F 2 τ) :
    ∃ s : Solution c ν T F (fun _ => 0) (fun _ => 0),
      ∃ w : ℝ → X Ω, ContinuousOn w (Icc 0 T) ∧ w 0 = x ∧
        ∀ t ∈ Icc 0 T, val Ω (w t) = s.U t := by
  obtain ⟨a⟩ := h.exists_energy_velocity hT hν (val Ω x) (val_mem Ω x) F hf
  have he := h.strong_evolution hν
  obtain ⟨p⟩ := he T hT x F hf a
  obtain ⟨s,hs⟩ := a.solution h he hf c
  refine ⟨s,fun t => reconstruction h.curl_bijective (p.z t),
    (reconstruction h.curl_bijective).continuous.comp_continuousOn p.continuous,
    val_injective h.isOpen ((p.recover h 0 ⟨le_rfl,hT.le⟩).trans a.initial),?_⟩
  rw [hs]
  exact p.recover h

end LocalizedBoundary
