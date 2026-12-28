module
public import SingleControl.UniformReturnCommands
public import SingleControl.UniformReturnDrift
public import Planar.Multiple.Advance

/-! Physical endpoints on arbitrary subintervals of a prescribed horizon. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

structure Parameters (Ω : Set Plane) (l L R T : ℝ) where
  ν : ℝ
  band : ν ∈ Icc l L
  F : ℝ → H Ω
  mem : MemLp F 2 (volume.restrict (Icc (0:ℝ) T))
  mass : (∫ s in (0:ℝ)..T, ‖F s‖^2) ≤ R^2

abbrev Family (Ω : Set Plane) (l L R T : ℝ) :=
  Sheet (Solenoidal Ω) (Parameters Ω l L R T)

def End (ν a b : ℝ) (F : ℝ → H Ω) (x y : Solenoidal Ω) : Prop :=
  ∃ p : EnergyVelocity Ω ν (b-a) x.val (fun t => F (a+t)), p.U (b-a) = y.val

variable {F G : ℝ → H Ω} {x y z : Solenoidal Ω}

theorem exists_end (dom : Domain Ω Γ) (hν : 0 < ν) (hab : Window T a b)
    (hF : MemLp F 2 τ) (x : Solenoidal Ω) : ∃ y, End ν a b F x y := by
  have hd := sub_pos.mpr hab.2.1
  obtain ⟨p⟩ := dom.exists_energy_velocity hd hν _ x.property _
    (shift_force hab.1 hab.2.1.le hab.2.2 hF)
  exact ⟨⟨p.U (b-a),p.tangent _ (right_mem_Icc.mpr hd.le)⟩,p,rfl⟩

theorem End.unique (hx : End ν a b F x y) (hz : End ν a b F x z)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hab : Window T a b) (hF : MemLp F 2 τ) : y = z := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hz
  apply Subtype.ext
  rw [← hp,← hq]
  exact (p.unique q dom hν (shift_force hab.1 hab.2.1.le hab.2.2 hF)).1
    (right_mem_Icc.mpr (sub_nonneg.mpr hab.2.1.le))

theorem End.congr (hx : End ν a b F x y) (he : EqOn F G (Icc a b)) : End ν a b G x y := by
  obtain ⟨p,hp⟩ := hx
  have ht : EqOn (fun t => F (a+t)) (fun t => G (a+t)) (Icc 0 (b-a)) := by
    intro t ht
    exact he (show a+t ∈ Icc a b from ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩)
  obtain ⟨r,hr⟩ := Multiple.change_drive ht p
  exact ⟨r,by rw [hr,hp]⟩

theorem End.split (hx : End ν a c F x z) (dom : Domain Ω Γ) (hab : Window T a b)
    (hbc : Window T b c) (hF : MemLp F 2 τ) : ∃ y, End ν a b F x y ∧ End ν b c F y z := by
  obtain ⟨p,hp⟩ := hx
  have hs : b-a ∈ Icc 0 (c-a) := ⟨sub_nonneg.mpr hab.2.1.le, sub_le_sub_right hbc.2.1.le a⟩
  obtain ⟨r,hr,_⟩ := p.restrict_time hs.2
  obtain ⟨q,hq,_⟩ := p.restart dom (shift_force hab.1 (hab.2.1.trans hbc.2.1).le hbc.2.2 hF) hs
  refine ⟨⟨_,p.tangent _ hs⟩,⟨r,by rw [hr]⟩,?_⟩
  have hi : ∃ q : EnergyVelocity Ω ν (c-a-(b-a)) (p.U (b-a))
      (fun s => F (a+(b-a+s))), q.U (c-a-(b-a)) = z.val :=
    ⟨q,by rw [hq]; simpa only [add_sub_cancel] using hp⟩
  rw [show (fun s => F (a+(b-a+s))) = (fun s => F (b+s)) by
    funext s; rw [← add_assoc,add_sub_cancel],sub_sub_sub_cancel_right] at hi
  exact hi

theorem End.merge (hx : End ν a b F x y) (hy : End ν b c F y z)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hab : Window T a b) (hbc : Window T b c)
    (hF : MemLp F 2 τ) : End ν a c F x z := by
  obtain ⟨z',hz⟩ := exists_end dom hν
    (show Window T a c from ⟨hab.1,hab.2.1.trans hbc.2.1,hbc.2.2⟩) hF x
  obtain ⟨y',hy',hz'⟩ := hz.split dom hab hbc hF
  obtain rfl := hy'.unique hx dom hν hab hF
  obtain rfl := hz'.unique hy dom hν hbc hF
  exact hz

end Bounded
end SingleControl.UniformReturn
