module
public import SingleControl.EnergyMoments

/-!
# Energy classification in a bounded domain

Circulation disappears in the energy topology. On a disk, the surviving
coordinate is computed by pairing the velocity with rigid rotation, even
for incoming fields with no boundary trace.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing}
  {W : Set (X Ω)} {o : Plane} {v : X Ω}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Submodule ℝ (Solenoidal Ω)}

variable {x : Solenoidal Ω}
open FlowAnalysis.Separation (mem_iff_all_annihilators_vanish)

/-- The functional m on the energy space. Only used on disk domains. -/
def angular (dom : Domain Ω Γ) : Solenoidal Ω →L[ℝ] ℝ :=
  (axial dom).comp (Solenoidal Ω).subtypeL

theorem angular_formula (dom : Domain Ω Γ) (ho : diskAt Ω o) (x : Solenoidal Ω) :
    angular dom x = -2 * ∫ y in Ω, ⟪axisField o y,x.val y⟫_ℝ :=
  axial_eq dom ho _

theorem angular_eq (dom : Domain Ω Γ) (ho : diskAt Ω o) (hc : circulation v = 0) :
    angular dom (energy Ω v) = moment o v :=
  axial_zero_mass dom ho hc

theorem angular_path (ho : diskAt Ω o) {S s : ℝ} {Y : Motion Ω} (h : Path dom Y S)
    (hs : s ∈ Icc 0 S) (v : X Ω) :
    angular dom (energy Ω (evolution h.rich hs v)) = angular dom (energy Ω v) := by
  obtain ⟨R,hr,hR⟩ := ho
  change axial dom (val Ω _) = axial dom (val Ω _)
  rw [axial_weight dom hR hr,axial_weight dom hR hr,← inertia_identity dom,
    ← inertia_identity dom,← mass_identity dom,← mass_identity dom,
    path_invariant (angular_wall hR) h hs,path_invariant (fun y _ => mass_eq y) h hs]

/-- No energy-continuous circulation functional is used. A continuous
identity on the zero-circulation subspace already holds on all of H. -/
theorem extend (dom : Domain Ω Γ) {f g : Solenoidal Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ v : X Ω, circulation v = 0 → f (energy Ω v) = g (energy Ω v)) :
    ∀ x, f x = g x := by
  have hd := energy_dense dom (observe dom mass).ker
    (fun z hz => (mass_identity dom z).trans hz)
  intro x
  refine closure_minimal ?_ (isClosed_eq hf hg) (hd x)
  rintro _ ⟨v,hv,rfl⟩
  exact he v ((mass_identity dom v).symm.trans hv)

def BalancedZero (dom : Domain Ω Γ) (W : Set (X Ω)) (x : Solenoidal Ω) : Prop :=
  ∀ o, diskAt Ω o → (∀ w ∈ W, angular dom (energy Ω w) = 0) → angular dom x = 0

theorem balanced_zero (hx : x ∈ space dom (energy Ω) kind W) : BalancedZero dom W x := by
  intro o ho hw
  exact minimal (E := (angular dom).ker) (kind := kind) (H := W)
    ⟨hw,(angular dom).isClosed_ker,invariant_kernel _ _ _ _
      (fun _ _ h _ hs => angular_path ho h hs)⟩ hx

theorem lower_zero (he : admissible dom (energy Ω) kind W E) (hl : Local (energy Ω) E)
    (hb : BalancedZero dom W x) : x ∈ E := by
  apply (mem_iff_all_annihilators_vanish E he.2.1 x).mpr
  intro f hf
  have hm := moments he.2.1 he.2.2 hl (f.comp (energy Ω))
    (fun v hv => hf _ hv)
  rcases hm with ⟨d,hd⟩ | ⟨o,ho,d,e,hd⟩
  · apply extend dom f.continuous continuous_const _ x
    intro v hv
    exact (hd v).trans (by rw [hv,mul_zero])
  have hfe : ∀ y, f y = e * angular dom y := by
    apply extend dom f.continuous (continuous_const.mul (angular dom).continuous)
    intro v hv
    exact (hd v).trans (by rw [hv,mul_zero,zero_add,Pi.mul_apply,angular_eq dom ho hv])
  rw [hfe]
  by_cases he' : e = 0
  · rw [he',zero_mul]
  apply mul_eq_zero_of_right
  apply hb o ho
  intro w hw
  exact (mul_eq_zero.mp ((hfe _).symm.trans (hf _ (he.1 w hw)))).resolve_left he'

/-- The bounded energy entries of Theorem 4.2 for either forcing rule.
The only possible constraint is angular momentum on a disk. -/
theorem table_zero (dom : Domain Ω Γ) (kind : Forcing) (W : Set (X Ω)) :
    Local (energy Ω) (space dom (energy Ω) kind W) ↔
    ∀ x, x ∈ space dom (energy Ω) kind W ↔ BalancedZero dom W x := by
  constructor
  · intro hl x
    exact ⟨balanced_zero,lower_zero (admissible_space dom _ _ W) hl⟩
  · intro hm
    refine local_of_lower_bound dom ?_
    intro v hc hv
    exact (hm _).mpr (fun o ho _ => (angular_eq dom ho hc).trans (hv o ho))

/-- The H¹ angular condition agrees with the physical functional once
the zero-circulation condition is imposed. -/
theorem balance_iff (dom : Domain Ω Γ) (hw : ∀ w ∈ W, circulation w = 0) (hc : circulation v = 0) :
    Balanced W v ↔ BalancedZero dom W (energy Ω v) := by
  constructor
  · intro h o ho hm
    rw [angular_eq dom ho hc]
    exact h o ho fun w h' => (angular_eq dom ho (hw w h')).symm.trans (hm w h')
  · intro h o ho hm
    rw [← angular_eq dom ho hc]
    exact h o ho fun w h' => (angular_eq dom ho (hw w h')).trans (hm w h')

/-- One simultaneous statement for both columns and both choices of forcing.
The angular constraint is vacuous off a disk or in the presence of an
actuator carrying nonzero angular momentum. -/
theorem theorem_4_2_bounded (dom : Domain Ω Γ) {ι : Type} {w : ι → X Ω}
    (hw : FixedWall.Profiles w) (kind : Forcing) :
    let H := range w
    (Local (energy Ω) (space dom (energy Ω) kind H) ↔
      ∀ x, x ∈ space dom (energy Ω) kind H ↔ BalancedZero dom H x) ∧
    (Local (identity Ω) (space dom (identity Ω) kind H) ↔
      ∀ v, v ∈ space dom (identity Ω) kind H ↔
        circulation v = 0 ∧ BalancedZero dom H (energy Ω v)) := by
  have hw' : ∀ u ∈ range w, circulation u = 0 := by
    rintro _ ⟨i,rfl⟩
    exact (hw.tests dom i).2
  refine ⟨table_zero dom kind _,?_⟩
  rw [table_one dom kind hw']
  exact forall_congr' fun _ => iff_congr Iff.rfl (and_congr_right fun hc =>
    balance_iff dom hw' hc)

end SingleControl.Energy
