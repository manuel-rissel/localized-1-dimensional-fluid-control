module
public import SingleControl.IncomingLimit
public import SingleControl.ConePointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The positive passage in the arclength coordinates of the inlet -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl Planar.InletProof
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ}

theorem length_match (hd : c.Aligned d) : d.L = c.L := by
  have hy : (3/2:ℝ) ∈ Ioo 1 2 := by constructor <;> norm_num
  have hy' := Ioo_subset_Icc_self hy
  have hh := inlet_normal hd hy
  rw [d.rate_inlet _ hy',← hd.normal _ hy'] at hh
  obtain ⟨ρ,_,_,hn,_,he⟩ := d.normal _ (label_open (label_subset (Or.inl hy)))
  have hne : d.n (3/2) ≠ 0 := by
    rw [he]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) hn
  exact smul_left_injective ℝ hne hh

variable (p : Densities c) (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

abbrev fieldTrace := @lifted Ω (frontier Ω) (Wall.pair p hφ hne) d w j (2/3)

include hd in
theorem trace_at {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2) :
    fieldTrace p hφ hne j (d.ξ y) = φ (c.inletPos y) := by
  let pa : GatePair := Wall.pair p hφ hne
  have he : @GatePair.trace pa = pull c ((3/2:ℝ) • φ) := rfl
  change (2/3:ℝ) * j.scalar.ζ (d.ξ y) = _
  rw [j.scalar.inlet y (label_open (label_subset (Or.inl hy))),he,pull_inlet c _ hy,
    length_match hd,Pi.smul_apply,smul_eq_mul]
  field_simp [c.pos.ne']

theorem trace_sub :
    frontier Ω ∩ Function.support (fieldTrace p hφ hne j) ⊆ d.ξ '' Ioo (1:ℝ) 2 := by
  let pa : GatePair := Wall.pair p hφ hne
  have he : @GatePair.trace pa = pull c ((3/2:ℝ) • φ) := rfl
  rintro x ⟨hx,hx'⟩
  change (2/3:ℝ) * j.scalar.ζ x ≠ 0 at hx'
  by_cases h : x ∈ d.ξ '' Icc (1:ℝ) 4
  · obtain ⟨y,hy,rfl⟩ := h
    refine ⟨y,?_,rfl⟩
    by_contra h
    rw [j.scalar.inlet y (label_open hy),he,map_smul,Pi.smul_apply,
      Wall.pull_inlet_zero hφ y h,smul_zero,zero_div,mul_zero] at hx'
    contradiction
  exact False.elim (hx' (by rw [j.scalar.outer x hx h,mul_zero]))

end SingleControl.Reversal
