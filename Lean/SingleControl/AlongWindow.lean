module
public import SingleControl.BoundedBulk
public import Boundary.ReferenceWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local drift estimates along a curve with positive clearance -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ E A : Set Plane} {b ν δ κ B M ε : ℝ} {F : ℝ → H Ω}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω} {f g : Plane → ℝ} {x u : Scalar Ω}
local notation "μ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) 1)


variable {L r q d η : ℝ} {V : ℝ → Plane → Vec} {a : ℝ → Plane} {e : ℝ → ℝ}

def Along (D : Drift Ω) (a : ℝ → Plane) (V : ℝ → Plane → Vec) (e : ℝ → ℝ) (L : ℝ) : Prop :=
  MemLp e 2 τ ∧ ∀ᵐ t ∂τ, 0 ≤ e t ∧ ∃ U : H Ω,
    (∀ p : Scalar Ω, ∀ᵐ y ∂μ, D t p y = p y • U y) ∧
    ∀ᵐ y ∂μ, ‖U y - V t (a t)‖ ≤ L * ‖vector y - vector (a t)‖ + e t

def arcWeight (L : ℝ) := Real.exp (-((3+L)*1))/2

theorem arcWeight_pos (L : ℝ) : 0 < arcWeight L := by unfold arcWeight; positivity

def Room (κ L q d : ℝ) : Prop :=
  2*κ ≤ (arcWeight L * q)^2 ∧ d*κ ≤ (3/4)*(arcWeight L * q)^2

def Curve (a : ℝ → Plane) (V : ℝ → Plane → Vec) : Prop :=
  ContDiff ℝ 1 a ∧ Continuous (fun t => V t (a t)) ∧
  ∀ t, HasDerivAt (fun t => vector (a t)) (V t (a t)) t

theorem Along.window (ha : Curve a V) (hd : Along D a V e L)
    (hL : 0 ≤ L) (hq : 0 < q) (hp : 0 < κ) (hr : Room κ L q d)
    (he : accumulated e 1 ≤ arcWeight L * q)
    {k : ℝ} (hi : ∀ᵐ y ∂μ, dist y (a 0) < q → |u y - k| ≤ η)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ frontier Ω, dist y (a t) < q → |k| ≤ η) :
    PathWindow D κ 1 u (fun _ _ => 0) (a 1) k η d := by
  refine ⟨0,L,q,fun t => vector (a t),fun t => V t (a t),e,le_rfl,zero_le_one,hL,hq,?_⟩
  simp only [sub_zero,zero_add]
  refine ⟨?_,?_,Eventually.of_forall ha.2.2,hd.1,hd.2.mono (fun _ h => h.1),
    he,hr.1,(le_div_iff₀ hp).mpr hr.2,trivial,hd.2.mono (fun _ h => h.2),Or.inl ⟨trivial,?_⟩,?_⟩
  · exact (vectorEquiv.contDiff.comp ha.1).contDiffOn.absolutelyContinuousOnInterval
  · exact (memLp_two_iff_integrable_sq_norm ha.2.1.aestronglyMeasurable).mpr
      (ha.2.1.norm.pow 2).integrableOn_Icc
  · filter_upwards [hi] with y hy
    exact fun h => hy ((spatial_distance _ _).trans_lt h)
  · intro t ht y hy h
    simpa using hb t ht y hy ((spatial_distance _ _).trans_lt h)

end SingleControl.Reversal
