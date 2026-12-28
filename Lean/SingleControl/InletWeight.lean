module
public import SingleControl.InletOrientation
import Mathlib.Tactic.Linarith

/-! # The harmonic field with trace equal to the square of the normal speed times the inlet profile -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ} {Y : H Ω}


def Weighted (p : Densities c) (φ : ℝ → ℝ) (g : Switched.Stream) :=
  g.Harmonic Ω ∧ (∀ s ∈ Ioo 0 c.L, g.ψ (c.ξ s) = p.u s ^ 2 * φ s) ∧
    ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → g.ψ x = 0

variable (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem on_inlet (p : Densities c)
    {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
    (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w) :
    frontier Ω ∩ Function.support (fieldTrace p hφ hne j) ⊆ c.ξ '' Ioo 0 c.L := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := trace_sub p hφ hne j hx
  exact ⟨c.inletPos y,c.inlet_iff.mpr hy,(hd.inlet _ (Ioo_subset_Icc_self hy)).symm⟩

include hd in
theorem inlet_value {s : ℝ} (hs : s ∈ Ioo 0 c.L) :
    fieldTrace p hφ hne j (c.ξ s) = φ s := by
  let y := 1+s/c.L
  have he : c.inletPos y = s := by
    simp only [Arcs.inletPos,y,add_sub_cancel_left]
    field_simp [c.pos.ne']
  have hy := c.inlet_iff.mp (he.symm ▸ hs)
  have ht := trace_at p hφ hne hd j hy
  rwa [hd.inlet _ (Ioo_subset_Icc_self hy),he] at ht

include hd in
theorem weight_extension (dom : Domain Ω Γ) (v : Cut.OutwardLift p Y) :
    ∃ (ρ : Plane → ℝ) (g : Switched.Stream), Injection.Depth Ω ρ ∧ Weighted p φ g ∧
      EqOn g.ψ (weight (speed ρ v.inward.Z) (fieldTrace p hφ hne j)) (frontier Ω) ∧
      ∀ x ∈ frontier Ω, fieldTrace p hφ hne j x ≠ 0 → 0 < speed ρ v.inward.Z x := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨ρ,hρ,hv⟩ := common_depth dom v
  have hs := speed_smooth v.inward hρ
  have hf : ContDiff ℝ ∞ (fieldTrace p hφ hne j) := contDiff_const.mul j.scalar.smooth
  let a : Switched.Stream := ⟨_,hf.mul (hs.pow 2)⟩
  obtain ⟨g,hg,he⟩ := dom.dirichlet_solver a
  refine ⟨ρ,g,hρ,⟨hg,?_,?_⟩,he,?_⟩
  · intro s h
    have hx := c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self h))
    rw [he hx]
    change fieldTrace p hφ hne j _ * (speed ρ v.inward.Z _) ^ 2 = _
    rw [hv _ h,inlet_value hφ hne hd j h,mul_comm]
  · intro x hx hx'
    have hz : fieldTrace p hφ hne j x = 0 :=
      by_contra fun h => hx' (on_inlet hφ hne hd p j ⟨hx,h⟩)
    rw [he hx]
    change fieldTrace p hφ hne j _ * _ ^ 2 = _
    rw [hz,zero_mul]
  · intro x hx h
    obtain ⟨s,hs,rfl⟩ := on_inlet hφ hne hd p j ⟨hx,h⟩
    rw [hv _ hs]
    exact p.in_pos _ hs

end SingleControl.Reversal
