module
public import Boundary.TerminalValue
public import Boundary.PositiveTrace
public import Boundary.EnergyMomentum

/-!
# The free solution with the prescribed force

At positive times use the unique tangent jet of the continuous velocity.
It agrees almost everywhere with the energy representative, so the
momentum equation is unchanged. The vorticity trace is homogeneous
on the whole wall.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Filter

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}

theorem solution (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (he : StrongEvolution Ω ν) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (c : Chart Ω Γ) : ∃ s : Solution c ν T F (fun _ => 0) (fun _ => 0), s.U = a.U := by
  obtain ⟨D,hD,htr⟩ := a.strong_trace h he hf c
  let v := fun t => strongValue Ω (a.U t)
  let u := fun t => (⟨(v t).val,(v t).property.1⟩ : H1 Ω)
  have hu : u =ᵐ[volume.restrict (Ioo 0 T)] fun t =>
      (⟨(a.w t).val,(a.w t).property.1⟩ : H1 Ω) := by
    filter_upwards [a.strong_agrees h he hf] with t ht
    exact congrArg (fun w : X Ω => (⟨w.val,w.property.1⟩ : H1 Ω)) ht
  have hE := a.energy_H1.ae_eq hu.symm
  refine ⟨{
    U := a.U
    u := u
    ω := fun t => curl Ω (v t)
    Dω := D
    continuous := a.continuous
    energy := hE
    value := a.strong_value h he hf
    curl := fun t _ => (curl_agrees (v t) _).mpr rfl
    curl_continuous := (curl Ω).continuous.comp_continuousOn (a.strong_continuous h he hf)
    curl_energy := hD
    momentum := ?_
    normal := a.normal_zero c
    vorticity := htr },rfl⟩
  intro φ hφ hk hs hd χ hχ hkχ hsχ
  have hp := Free.residual_pairable (ν := ν) a.continuous hE hf hφ hk hχ
  have hm := a.momentum h hf φ hφ hk hs hd χ hχ hkχ hsχ
  refine ⟨Eventually.of_forall hp.1,hp.2.mono_set Ioo_subset_Icc_self,
    (integral_congr_ae ?_).trans hm.2.2⟩
  filter_upwards [hu] with t ht
  rw [ht]

theorem endpoint (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (he : StrongEvolution Ω ν) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (c : Chart Ω Γ) : Endpoint c ν T x F (fun _ => 0) (fun _ => 0) (a.U T) := by
  obtain ⟨s,hs⟩ := a.solution h he hf c
  exact ⟨s,(congrFun hs 0).trans a.initial,congrFun hs T⟩

end LocalizedBoundary.EnergyVelocity
