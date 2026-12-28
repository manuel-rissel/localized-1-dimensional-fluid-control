module
public import SingleControl.ClearanceBridgeSelector

/-! # The terminal cut with zero prescribed inlet vorticity

The normal component of the velocity is still controlled. The actual
negative cut already has zero vorticity trace, so no cone approximation
or preliminary reversal is required.
-/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall SingleControl.TransportBridge
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {Y : H Ω}
  {dom : Domain Ω Γ} {L T η a : ℝ} {m : Cut.OutwardLift p Y}
  {α : ℝ → ℝ}

theorem zero_joint {g : Signals c T} (hg : JointTrace c 0 α g) : g = 0 := by
  refine Lp.ext ?_
  filter_upwards [hg,Lp.coeFn_zero (BoundaryData c) 2 (time T)] with t ht ht'
  rw [ht',Pi.zero_apply]
  refine Lp.ext ?_
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy hy'
  rw [hy,hy',Pi.zero_apply,mul_zero]

theorem outflow_zero (hY : ProfileLift p Y) (h : Cut.realizes m dom) (hL : 0 < L) :
    Short dom c Y 0 ((Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen) L := by
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  obtain ⟨r,hr,hfree⟩ := short_free dom ha.le hd ht (half_pos he) X F
  obtain ⟨f,hf⟩ := joint_drive ha.le hr.1.le (by linarith [hr.2] : a+r ≤ T) F
  let R := (recover dom).comp X
  let D : K → Data Ω r := fun k => (R k,f k)
  have hp : Continuous D := R.continuous.prodMk f.continuous
  obtain ⟨s,hs,_,hs'⟩ := (h.finish hY zero_lt_one hL hr.1 (isCompact_range hp)
    (half_pos he) hr.1).exists
  obtain ⟨δ,hδ,hδ',hα,hcut⟩ := hs'.exists
  have hβ := negative hα hL hδ hδ'.le (sub_le_self r hs.le) rfl
    (η := η) (fun _ => by simpa using hη)
  have hφ : Inlet.Trace c 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨G,hG,Z,hZ⟩ := actual_response dom hY hφ hr.1 (one_background hα) R f F hf
  refine ⟨r,⟨hr.1.le,hr.2⟩,_,shift hβ ha.le hr.1,
    ⟨fun k => Z (k,()),Z.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun k => ⟨(hZ k ()).2,?_⟩⟩
  obtain ⟨q,z,hq,hz,he₁⟩ := cut_reads hL hr.1 hcut (D k) (mem_range_self k)
  have hread := (hZ k ()).1
  rw [zero_joint (hG ())] at hread
  change ‖Z (k,()) - (Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen (X k)‖ < ε
  rw [hread.unique hz hY hα.smooth.continuous hr.1.le]
  let V := Cut.last m.flow dom.isOpen L hL.le
  let S := V.operator dom.isOpen
  have he₂ : ‖S q - S (X k)‖ < ε/2 := by
    rw [← map_sub]
    exact (V.norm_act dom.isOpen _).trans_lt (hfree k q (gap_force hq (hf k)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add he₁ he₂).trans_eq (add_halves _))

/-- With no reversal there is an empty prefix, followed by one cut.
The time signal is independent of the parameter of the zero fields. -/
theorem idle_timeline (A : Type) [TopologicalSpace A] (ha : a ≤ T) (hη : 0 < η)
    (h : Window a T L (η/2) α) : Vary.Timeline a T L η (fun _ : A => α) := by
  refine ⟨⟨fun _ => h.piece.smooth,⟨_,h.piece.compact,h.piece.support,
    fun _ => Subset.refl _⟩,fun n =>
    (h.piece.smooth.continuous_iteratedDeriv n (by simp)).comp continuous_snd⟩,
    fun _ => ⟨?_,a,a,le_rfl,le_rfl,ha,0,α,.idle (half_pos hη) a,h,(zero_add _).symm⟩⟩
  exact ⟨{h.piece with bound := fun t ht =>
    (h.piece.bound t ht).trans (add_le_add le_rfl (half_lt_self hη).le)},
    fun t ht => (h.upper t ht).trans (half_lt_self hη).le⟩

end SingleControl.ClearanceBridge
