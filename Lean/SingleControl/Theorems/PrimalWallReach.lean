module

public import SingleControl.Theorems.PrimalWallMoments
public import SingleControl.InteriorBridgeMatching

/-! # Strong endpoint families for a prescribed terminal window -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior WallEvolution
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {ι : Type} [Fintype ι] {w : ι → X Ω}
  {T ν b : ℝ} {x : H Ω} {F : ℝ → H Ω} {kind : Energy.Forcing}

/-- Start freely from the given energy state. After a positive waiting
time the preceding density theorem applies to the strong state, with
the body force shifted by the same amount. -/
theorem dense_reach (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hl : Energy.Local (Energy.identity Ω)
      (Energy.space dom (Energy.identity Ω) kind (range w)))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    DenseFamilies (Interior.Reach ν b T x F w) := by
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨s,hbs,hst⟩ := exists_between hbt
  have hs := hb.trans_lt hbs
  have hf₀ := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hst.le))
  obtain ⟨e⟩ := dom.exists_energy_velocity hs hν x hx F hf₀
  let u := strongValue Ω (e.U s)
  have hu : val Ω u = e.U s := e.strong_value dom (dom.strong_evolution hν) hf₀ s ⟨hs,le_rfl⟩
  intro K _ _ V ε hε
  have hden := dense dom hw hl hν (sub_pos.mpr hst)
    (Passage.shift_force hs.le hst.le le_rfl hf) (ContinuousMap.const K u)
  obtain ⟨U,hU,hclose⟩ := hden.exists_dist_lt V hε
  obtain ⟨α,hα,_,⟨J,hJ,hj,hsub⟩,hend⟩ := Multiple.actual_clock hU
  refine ⟨U,?_,?_⟩
  · intro p
    have hp (i) : Pulse T (α p i) := ⟨hα p i,
      hJ.of_isClosed_subset (isClosed_tsupport _) (hsub p i),
      (hsub p i).trans (hj.trans (Ioo_subset_Ioo hs.le le_rfl))⟩
    have hEq : EqOn (Multiple.drive F w (α p)) F (Icc 0 s) := by
      intro t ht
      exact Multiple.drive_eq F w fun i => image_eq_zero_of_notMem_tsupport
        (fun hm => ht.2.not_gt (hj (hsub p i hm)).1)
    obtain ⟨r,hr⟩ := hend p
    exact ⟨α p,fun i => ⟨hα p i,(hp i).compact,
      (hsub p i).trans (hj.trans (Ioo_subset_Ioo hbs.le le_rfl))⟩,
      Interior.joining dom hν hs hst hx hf₀ (Multiple.drive_mem hp hf w) hEq e hu ⟨r,hr.symm⟩⟩
  intro p
  rw [← dist_eq_norm]
  rw [dist_comm] at hclose
  exact (ContinuousMap.dist_lt_iff hε).mp hclose p

end SingleControl.Theorems.PrimalWall
