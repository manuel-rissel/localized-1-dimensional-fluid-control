module
public import SingleControl.Theorems.ConstantBounded
public import SingleControl.EnergyTable

/-! # Lower bounds for arbitrary stationary-invariant subspaces -/

@[expose] public noncomputable section
namespace SingleControl.Stationary
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Shifts
open FlowAnalysis.Separation (mem_iff_all_annihilators_vanish)
open SingleControl.Energy (angular angular_eq)

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V} {W : Set (X Ω)}

/-- Every zero-circulation field is included, subject only to the disk
moment when it vanishes on all the supplied profiles. The profile set
may be empty. -/
theorem Mix.lower_one (h : Mix dom j E) (hc : IsClosed (E : Set V))
    (hl : Energy.Local j E) (hw : ∀ w ∈ W, j w ∈ E) (hz : ∀ w ∈ W, circulation w = 0)
    {v : X Ω} (hv : circulation v = 0) (hb : Energy.Balanced W v) :
    j v ∈ E := by
  change v ∈ E.comap j.toLinearMap
  apply (mem_iff_all_annihilators_vanish _ (hc.preimage j.continuous) v).mpr
  intro f hf
  rcases h.moments hc hl f hf with ⟨d,hd⟩ | ⟨o,ho,d,e,hd⟩
  · rw [hd,hv,mul_zero]
  rw [hd,hv,mul_zero,zero_add]
  by_cases he : e = 0
  · rw [he,zero_mul]
  apply mul_eq_zero_of_right
  apply hb o ho
  intro w hW
  have hh := hf w (hw w hW)
  rw [hd,hz w hW,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left he

/-- The zero-circulation fields are dense in energy. Consequently an
energy-continuous obstruction can only be angular momentum on a disk. -/
theorem Mix.lower_zero {A : Submodule ℝ (Solenoidal Ω)}
    (h : Mix dom (energy Ω) A) (hc : IsClosed (A : Set (Solenoidal Ω)))
    (hl : Energy.Local (energy Ω) A) (hw : ∀ w ∈ W, energy Ω w ∈ A)
    {x : Solenoidal Ω} (hb : Energy.BalancedZero dom W x) : x ∈ A := by
  apply (mem_iff_all_annihilators_vanish A hc x).mpr
  intro f hf
  have hm := h.moments hc hl (f.comp (energy Ω)) (fun _ hv => hf _ hv)
  rcases hm with ⟨d,hd⟩ | ⟨o,ho,d,e,hd⟩
  · apply Energy.extend dom f.continuous continuous_const _ x
    intro v hv
    exact (hd v).trans (by rw [hv,mul_zero])
  have he : ∀ y, f y = e * angular dom y := by
    apply Energy.extend dom f.continuous (continuous_const.mul (angular dom).continuous)
    intro v hv
    exact (hd v).trans (by rw [hv,mul_zero,zero_add,Pi.mul_apply,angular_eq dom ho hv])
  rw [he]
  by_cases he' : e = 0
  · rw [he',zero_mul]
  apply mul_eq_zero_of_right
  apply hb o ho
  intro w hW
  exact (mul_eq_zero.mp ((he _).symm.trans (hf _ (hw w hW)))).resolve_left he'

end SingleControl.Stationary
