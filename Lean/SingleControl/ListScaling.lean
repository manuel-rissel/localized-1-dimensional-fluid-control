module
public import SingleControl.ListScalingTerminal
import Mathlib.Tactic.Ring

/-! # Joint availability at every positive viscosity -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Scaling
open LocalizedBoundary LocalizedBoundary.Spatial Set MeasureTheory Filter
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {dom : Domain Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {Y : H Ω} {T ν K : ℝ} {l : VelocityInterpolation Ω K}


theorem joint (hν : 0 < ν) {g : Signals c T} {g' : Signals c (ν*T)}
    (hg : ⇑g =ᵐ[time T] fun t => ν • g' (ν*t)) (h : JointTrace c φ α g') :
    JointTrace c φ (amplitude ν α) g := by
  filter_upwards [hg,(clock hν).ae h] with t he ht
  rw [he]
  filter_upwards [Lp.coeFn_smul ν (g' (ν*t)),ht] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,amplitude,mul_assoc]

theorem list (hν : 0 < ν) {g : Signals c T} {g' : Signals c (ν*T)}
    {n : ℕ} {P D : Fin n → ℝ → ℝ}
    (hg : ⇑g =ᵐ[time T] fun t => ν • g' (ν*t))
    (h : ∀ᵐ t ∂time (ν*T), ⇑(g' t) =ᵐ[Cone.Inlet.ds c]
        fun r => amplitude ν⁻¹ α t * φ r + ∑ j, amplitude ν⁻¹ (D j) t * P j r) :
    ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Cone.Inlet.ds c]
        fun r => α t * φ r + ∑ j, D j t * P j r := by
  filter_upwards [hg,(clock hν).ae h] with t he ht
  rw [he]
  filter_upwards [Lp.coeFn_smul ν (g' (ν*t)),ht] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,mul_add,Finset.mul_sum]
  simp only [amplitude,inv_mul_cancel_left₀ hν.ne',mul_assoc,mul_inv_cancel_left₀ hν.ne']

theorem primitive (hν : 0 < ν) (α : ℝ → ℝ) (t : ℝ) :
    Pulse.primitive (amplitude ν⁻¹ α) (ν*t) = Pulse.primitive α t := by
  rw [← Pulse.rescale_primitive hν]
  exact congrArg (fun f => Pulse.primitive f t) (undo hν α)

end SingleControl.Reflection.Scaling

namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial Set MeasureTheory Filter
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {dom : Domain Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {Y : H Ω} {n : ℕ} {P : Fin n → ℝ → ℝ}

theorem UnitAvailableList.availableList (h : UnitAvailableList dom c Y φ P)
    (hY : ProfileLift p Y) : AvailableList dom c Y φ P := by
  intro ν T η ε hν hT hη hε K L _ _ _ _ _ _ X₀ f A D hA hD
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  refine (h (ν*T) η (ε/ν) (mul_pos hν hT) hη (div_pos hε hν) K L
    (ν⁻¹ • X₀) (R.comp f) (fun i => amplitude ν⁻¹ (A i))
    (fun j i => amplitude ν⁻¹ (D j i)) (Scaling.shrink hν hA)
    (fun j => Scaling.shrink hν (hD j))).elim ?_
  rintro B ⟨⟨J,hB⟩,he,hb,hw⟩
  refine ⟨fun i => amplitude ν (B i),Scaling.background hν hB,fun i => ?_,fun i t => ?_,?_⟩
  · exact (Pulse.rescale_primitive hν (B i) T).trans
      ((he i).trans (Scaling.primitive hν (A i) T))
  · have hh := hb i (ν*t)
    rw [Scaling.primitive hν] at hh
    rw [show Pulse.primitive (amplitude ν (B i)) t = _ from Pulse.rescale_primitive hν (B i) t]
    exact hh
  intro k i
  have hf := Scaling.drive hν (hR (f k) (f k) Filter.EventuallyEq.rfl)
  obtain ⟨g,h',u,v,hg,hg',hu,hv,hclose⟩ := hw k i
  refine (Scaling.signal (dom := dom) hν g).elim ?_
  rintro G ⟨hG,hW⟩
  refine (Scaling.signal (dom := dom) hν h').elim ?_
  rintro H ⟨hH,hZ⟩
  refine ⟨G,H,ν • u,ν • v,Scaling.joint hν hG hg,
    Scaling.list (α := A i) (D := fun j => D j i) hν hH hg',?_,?_,?_⟩
  · exact Scaling.terminal hY (hB.valid i).smooth.continuous hν hf hW hu
  · obtain ⟨I,hI⟩ := Scaling.shrink hν hA
    have hp := Scaling.terminal (x := X₀ k) hY (hI.valid i).smooth.continuous hν hf hZ hv
    rw [Scaling.undo hν] at hp
    exact hp
  · rw [← smul_sub,norm_smul_of_nonneg hν.le]
    exact (lt_div_iff₀' hν).mp hclose

end SingleControl.Reflection
