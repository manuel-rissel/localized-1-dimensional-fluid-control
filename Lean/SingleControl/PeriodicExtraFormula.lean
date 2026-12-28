module
public import SingleControl.PeriodicExtraCell
public import SingleControl.Periodic

/-! # An explicit physical profile in any translated orthogonal chart -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter Metric Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk mem_disk)
open FlowAnalysis.PhysicalStress (divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology ComplexConjugate
local notation "P" => ℝ × ℝ
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
variable {z y : P} {m n : ℂ} {b R L r κ η D : ℝ} {u : P → P}

open FlowAnalysis ControlFoundations Planar.Dependency Planar.TorusCriterion
open Registry (period period_pos)
open PhysicalObservations (representativeField lift_representativeField)
open ActuatorFormula (radius radius_scale)
variable {a : ℝ}
attribute [local irreducible] TorusSobolev.HasOrder

open Registry (Torus toTorus lift toL2 IsSmooth haar)
open ActuatorFormula (A M H c d)
variable {e : Frame} {W W' : C(Torus, P)}

/-- Both position and velocity are expressed in the chosen frame. No global
action of a general planar rotation on the torus is used. -/
def Formula (e : Frame) (W : C(Torus, P)) (z : P) (a : ℝ) : Prop :=
  (∀ x : P, radius x ≤ 3*a → lift W (z + axes e x) =
    axes e (A a x + (M a (c a) x + H a (d a) x))) ∧
  (∀ q ∉ Periodic.Disk z (3*a), W q = 0)

theorem Formula.unique (h : Formula e W z a) (h' : Formula e W' z a) : W = W' := by
  ext1 q
  by_cases hq : q ∈ Periodic.Disk z (3*a)
  · obtain ⟨x,hx,rfl⟩ := hq
    obtain ⟨x,rfl⟩ := (axes e).surjective x
    change radius (axes e x) ≤ 3*a at hx
    rw [axes_radius] at hx
    exact (h.1 x hx).trans (h'.1 x hx).symm
  · rw [h.2 q hq,h'.2 q hq]

theorem Formula.support (h : Formula e W z a) (ha : 0 < a) :
    tsupport W ⊆ Periodic.Disk z (5*a/2) := by
  apply closure_minimal _ (Periodic.disk_closed _ _)
  intro q hq
  have hne : W q ≠ 0 := hq
  obtain ⟨x,hx,rfl⟩ := show q ∈ Periodic.Disk z (3*a) from by
    by_contra hf
    exact hne (h.2 q hf)
  obtain ⟨x,rfl⟩ := (axes e).surjective x
  change radius (axes e x) ≤ 3*a at hx
  rw [axes_radius] at hx
  refine ⟨axes e x,?_,rfl⟩
  change radius (axes e x) ≤ 5*a/2
  rw [axes_radius]
  by_contra! hf
  have he := h.1 x hx
  rw [Periodic.formula_outside ha hf.le,map_zero] at he
  exact hne he

/-- The vanishing support outside the embedded open disk fixes the values
on its boundary, where the closed chart is still injective. -/
theorem closed_formula (ha : 0 < a)
    (hi : InjOn toTorus {x : P | radius (x-z) ≤ 3*a})
    (hs : tsupport W ⊆ toTorus '' disk z (3*a))
    (he : ∀ x : P, radius x < 3*a →
      lift W (z + axes e x) = axes e (Planar.Profile.raw a 0 x)) :
    Formula e W z a := by
  have hmem (q : Torus) (hq : W q ≠ 0) : ∃ y : P, radius (y-z) < 3*a ∧ toTorus y = q := by
    obtain ⟨y,hy,hf⟩ := hs (subset_tsupport _ hq)
    exact ⟨y,(Periodic.mem_disk_iff ha z y).mp hy,hf⟩
  constructor
  · intro x hx
    rcases hx.eq_or_lt with h|h
    · rw [Periodic.formula_outside ha (by linarith),map_zero]
      by_contra hh
      obtain ⟨y,hy,hf⟩ := hmem _ hh
      have hy' : y = z + axes e x := hi hy.le (by
        change radius (z + axes e x - z) ≤ 3*a
        rwa [add_sub_cancel_left,axes_radius]) hf
      rw [hy',add_sub_cancel_left,axes_radius] at hy
      exact h.not_lt hy
    · have hr := Periodic.raw_eq ha 0 x
      rw [zero_add] at hr
      rw [he x h,hr]
  · intro q hq
    by_contra h
    obtain ⟨y,hy,hf⟩ := hmem q h
    exact hq ⟨y-z,hy.le,by simpa only [add_sub_cancel] using hf⟩

/-- The exact formula and regularity, now using the physical radius a. -/
structure Physical (e : Frame) (W : C(Torus, P)) (z : P) (a : ℝ) : Prop where
  formula : Formula e W z a
  smooth : IsSmooth W
  support : tsupport W ⊆ Periodic.Disk z (5*a/2)
  compact : HasCompactSupport W
  solenoidal : ∀ x, Registry.divergence (lift W) x = 0
  mean_zero : (∫ q, W q ∂haar) = 0
  nonzero : toL2 W ≠ 0

theorem physical (e : Frame) (ha : 0 < a)
    (hi : InjOn toTorus {x : P | radius (x-z) ≤ 3*a}) :
    Physical e (field e (period⁻¹ • z) (div_pos ha period_pos)) z a := by
  have hb := div_pos ha period_pos
  have ho := Periodic.flat_of_chart ha hi
  have he := smul_inv_smul₀ period_pos.ne' z
  have hm := mul_div_cancel₀ a period_pos.ne'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := chart_properties e hb ho
  rw [he,hm] at h₂
  have hf : Formula e (field e (period⁻¹ • z) hb) z a := by
    apply closed_formula ha hi h₂
    intro x hx
    have hx' := chart_inside e hb ho (x := x) (by rwa [hm])
    rwa [he,hm] at hx'
  exact ⟨hf,h₁,hf.support ha,h₃,h₄,h₅,chart_nonzero e hb ho⟩

theorem Formula.physical (h : Formula e W z a) (ha : 0 < a)
    (hi : InjOn toTorus {x : P | radius (x-z) ≤ 3*a}) : Physical e W z a := by
  have hf := PeriodicExtra.physical e ha hi
  rw [h.unique hf.formula]
  exact hf

end SingleControl.PeriodicExtra
