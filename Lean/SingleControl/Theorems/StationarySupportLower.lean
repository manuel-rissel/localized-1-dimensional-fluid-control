module
public import SingleControl.Theorems.StationarySupportBounded
public import SingleControl.EnergyTable

/-! # The wall obstructions and both lower inclusions after support transport -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.StationarySupport
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Shifts TwoDisk
open SingleControl.Counting
open scoped Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

open FlowAnalysis.Separation (mem_iff_all_annihilators_vanish)
open SingleControl.Energy (angular angular_eq)

variable {W : Set (X Ω)}

/-- The polynomial obtained from the transported classes is constant on
the wall by the trace test for the very same stationary interactions. -/
theorem moments (h : Stationary.Mix dom j E) (hc : IsClosed (E : Set V))
    (hl : Energy.Local j E) : MomentForm (E.comap j.toLinearMap) := by
  have hp := (bounded h hc hl).2.2.2.2
  obtain ⟨z,r,hr,hi,hlocal⟩ := hl
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have he : IsClosed ((E.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hav := (tests_le_iff dom).mpr ((lemma_6_1 dom hr hsub he).mp hlocal)
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨d⟩ := Tests.traceData hsub hav (Tests.traceRich dom ho hn hsub hG)
    hG.flux (constant_paths dom _).paths he h.patch
  exact moment_form_of_traces dom hp d

/-- Zero circulation suffices except for a possible disk obstruction. -/
theorem lower_one (h : Stationary.Mix dom j E) (hc : IsClosed (E : Set V))
    (hl : Energy.Local j E) (hw : ∀ w ∈ W, j w ∈ E) (hz : ∀ w ∈ W, circulation w = 0)
    {v : X Ω} (hv : circulation v = 0) (hb : Energy.Balanced W v) :
    j v ∈ E := by
  change v ∈ E.comap j.toLinearMap
  apply (mem_iff_all_annihilators_vanish _ (hc.preimage j.continuous) v).mpr
  intro f hf
  rcases moments h hc hl f hf with ⟨d,hd⟩ | ⟨o,ho,d,e,hd⟩
  · rw [hd,hv,mul_zero]
  rw [hd,hv,mul_zero,zero_add]
  by_cases he : e = 0
  · rw [he,zero_mul]
  apply mul_eq_zero_of_right
  apply hb o ho
  intro w hW
  have hw' := hf w (hw w hW)
  rw [hd,hz w hW,mul_zero,zero_add] at hw'
  exact (mul_eq_zero.mp hw').resolve_left he

/-- Energy closure eliminates the circulation obstruction. -/
theorem lower_zero {A : Submodule ℝ (Solenoidal Ω)}
    (h : Stationary.Mix dom (energy Ω) A) (hc : IsClosed (A : Set (Solenoidal Ω)))
    (hl : Energy.Local (energy Ω) A) (hw : ∀ w ∈ W, energy Ω w ∈ A)
    {x : Solenoidal Ω} (hb : Energy.BalancedZero dom W x) : x ∈ A := by
  apply (mem_iff_all_annihilators_vanish A hc x).mpr
  intro f hf
  have hm := moments h hc hl (f.comp (energy Ω)) (fun _ hv => hf _ hv)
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

end SingleControl.Theorems.StationarySupport
