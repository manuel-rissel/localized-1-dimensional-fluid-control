module
public import SingleControl.EnergyCoast

/-!
# Steering from any one of the four local saturation tests

The physical data are fixed throughout each experiment. The proof passes
from the return space to available translations, applies the moment
classification, and recovers the missing disk moment by viscous evolution.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior WallEvolution
open SingleControl.Interior (Solves Pack Reach joining)
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {ν T b ε : ℝ} {F : ℝ → H Ω} {x : H Ω}
variable {ι K E : Type} [Fintype ι] [MetricSpace K] [CompactSpace K]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {w : ι → X Ω} {kind : Forcing}
set_option maxHeartbeats 1600000
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- It suffices that one of the four generated spaces be locally saturating. -/
def Saturating (dom : Domain Ω Γ) (W : Set (X Ω)) : Prop :=
  ∃ kind : Forcing, Local (energy Ω) (space dom (energy Ω) kind W) ∨
    Local (identity Ω) (space dom (identity Ω) kind W)

theorem translated_one (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : FixedWall.Profiles w) (kind : Forcing) :
    space dom (identity Ω) kind (range w) ≤ FixedWall.translations ν T F w := by
  refine minimal ⟨?_,FixedWall.translations_closed _ _ _ _,one_stable dom hν hf kind w⟩
  intro v hv
  exact FixedWall.generated_translations dom hν hf (fun i => (hw.tests dom i).1)
    (Returns.contains (rule dom) (range w) hv)

theorem translated_zero (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : FixedWall.Profiles w) (kind : Forcing) :
    space dom (energy Ω) kind (range w) ≤ DiskControl.space (FixedWall.translations ν T F w) := by
  refine minimal ⟨?_,Submodule.isClosed_topologicalClosure _,energy_stable dom hν hf kind w⟩
  intro v hv
  exact DiskControl.lift_mem (translated_one dom hν hf hw kind
    ((admissible_space dom (identity Ω) kind (range w)).1 v hv))

theorem obstruction (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : FixedWall.Profiles w) (hs : Saturating dom (range w)) :
    MomentForm (FixedWall.translations ν T F w) := by
  obtain ⟨kind,hl|hl⟩ := hs
  · have he := admissible_space dom (energy Ω) kind (range w)
    exact DiskControl.larger (moments he.2.1 he.2.2 hl)
      (fun _ hv => closed_energy dom hν hf (translated_zero dom hν hf hw kind hv))
  · have he := admissible_space dom (identity Ω) kind (range w)
    exact DiskControl.larger (moments he.2.1 he.2.2 hl)
      (fun _ hv => translated_one dom hν hf hw kind hv)

/-- Strong uniform approximation of an arbitrary compact family. All
parameters use the same initial state, forcing, clock and viscosity. -/
theorem compact_family (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (V : C(K,X Ω)) (hε : 0 < ε) :
    ∃ (α : K → ι → ℝ → ℝ) (U : C(K,X Ω)), Pack b T α ∧
      (∀ p, Solves Ω ν T x (Multiple.drive F w (α p)) (U p)) ∧
      ∀ p, ‖U p - V p‖ < ε := by
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨l,hbl,hlt⟩ := exists_between hbt
  have hl := hb.trans_lt hbl
  have hf₀ := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hlt.le))
  obtain ⟨e⟩ := dom.exists_energy_velocity hl hν x hx F hf₀
  let u := strongValue Ω (e.U l)
  have hu : val Ω u = e.U l := e.strong_value dom (dom.strong_evolution hν) hf₀ l ⟨hl,le_rfl⟩
  let Y := ContinuousMap.const K u
  have hden := FixedWall.family_dense dom hν hf (obstruction dom hν hf hw hs)
    hl.le (sub_pos.mpr hlt) (by rw [add_sub_cancel]) Y
  obtain ⟨U,hU,hclose⟩ := hden.exists_dist_lt V hε
  obtain ⟨α,hα,hd,⟨J,hJ,hj,hsub⟩,hend⟩ := Multiple.actual_clock hU
  refine ⟨α,U,⟨hα,hd,J,hJ,hj.trans (Ioo_subset_Ioo hbl.le le_rfl),hsub⟩,?_,?_⟩
  · intro p
    have hp : ∀ i, Pulse T (α p i) := fun i =>
      ⟨hα p i,hJ.of_isClosed_subset (isClosed_tsupport _) (hsub p i),
        (hsub p i).trans (hj.trans (Ioo_subset_Ioo hl.le le_rfl))⟩
    have hEq : EqOn (Multiple.drive F w (α p)) F (Icc 0 l) := by
      intro t ht
      exact Multiple.drive_eq F w fun i => image_eq_zero_of_notMem_tsupport
        (fun hm => ht.2.not_gt (hj (hsub p i hm)).1)
    obtain ⟨s,hs⟩ := hend p
    exact joining dom hν hl hlt hx hf₀ (Multiple.drive_mem hp hf w) hEq e hu ⟨s,hs.symm⟩
  · rw [dist_comm] at hclose
    intro p
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_lt_iff hε).mp hclose p

theorem dense_reach (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    DenseFamilies (Reach ν b T x F w) := by
  intro K _ _ V ε hε
  obtain ⟨α,U,⟨hα,_,J,hJ,hj,hsub⟩,hU,hclose⟩ :=
    compact_family dom hw hs hν hb hbt hx hf V hε
  exact ⟨U,fun p => ⟨α p,fun i => ⟨hα p i,hJ.of_isClosed_subset
    (isClosed_tsupport _) (hsub p i),(hsub p i).trans hj⟩,hU p⟩,hclose⟩

/-- Theorem 4.2, bounded control conclusion for arbitrary linear observations. -/
theorem control_linear (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    (L : X Ω →L[ℝ] E) (hε : 0 < ε) :
    ∃ y ∈ Reach ν b T x F w, ‖y-v‖ < ε ∧ L y = L v :=
  linear_match (dense_reach dom hw hs hν hb hbt hx hf) L v hε

/-- Nonlinear observations for any locally saturating finite family,
including the disk with no direct input of angular momentum. -/
theorem control_nonlinear (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) {v : X Ω}
    {G : X Ω → E} {D : X Ω →L[ℝ] E} (hc : ∀ᶠ y in 𝓝 v, ContinuousAt G y)
    (hd : HasFDerivAt G D v) (hsurj : Function.Surjective D) (hε : 0 < ε) :
    ∃ y ∈ Reach ν b T x F w, ‖y-v‖ < ε ∧ G y = G v :=
  nonlinear_match (dense_reach dom hw hs hν hb hbt hx hf) hc hd hsurj hε

end SingleControl.Energy
