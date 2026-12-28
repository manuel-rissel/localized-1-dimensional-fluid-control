module
public import SingleControl.Theorems.ScalesCharts
public import SingleControl.Theorems.ScalesTail
public import SingleControl.InteriorBridgeTorus

/-! # Annular velocities at intrinsic torus centres -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted realize_mem_lifted)
open PeriodicFlowTorus (representative representative_spec)
open LocalTorusForcing (toTorus)
open PeriodicVortices (periodizeVector periodizeVector_shift)
open Periodization (periodize shift)
open Planar.Interior Shifts
open TwoDisk (Supported field_move relocate)
open SingleControl.InteriorBridge.Scales (Annuli)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)
local notation "σ" => PeriodGeometry.torusScale Registry.period_pos

/-- A shift in the chart commutes with periodization. -/
theorem translated (a : Annuli) (y : P) (i : ℕ) (x : P) :
    (wrap (a.supported y i)).val x =
      periodizeVector 1 (LocalizedBoundary.Extension.field (a.ψ i)) (x-y) := by
  have h := field_move (a.smooth i) 0 y
  simp only [neg_zero,show move (a.ψ i) 0 = a.ψ i by funext t; simp [move]] at h
  change periodizeVector 1 (LocalizedBoundary.Extension.field (move (a.ψ i) y)) x = _
  rw [h]
  simp only [periodizeVector,periodize,relocate,zero_sub,← sub_eq_add_neg,add_sub_right_comm]

theorem lift_independent (a : Annuli) (i : ℕ) {y z : P} (he : toTorus y = toTorus z) :
    wrap (a.supported y i) = wrap (a.supported z i) := by
  obtain ⟨n,hn⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles y z).mp he
  apply Subtype.ext
  funext x
  rw [translated,translated,← periodizeVector_shift 1 _ (x-y) n]
  rw [show x-y+shift 1 n = x-z by rw [← hn]; simp only [sub_add_eq_sub_sub,sub_add_cancel]]

/-- The periodic extension of a translated stream velocity, indexed by a
point of the physical torus. The arbitrary lift disappears by periodicity. -/
def torusField (a : Annuli) (q : Registry.Torus) (i : ℕ) : SmoothField :=
  wrap (a.supported (representative ((σ).symm q)) i)

theorem torusField_centre (a : Annuli) (y : P) (i : ℕ) :
    torusField a (centre y) i = wrap (a.supported y i) := by
  apply lift_independent
  rw [representative_spec,centre,Homeomorph.symm_apply_apply]

/-- The translated torus field agrees on every valid flat chart with the
unwrapped planar field, with no support outside the image of the chart. -/
theorem torusField_rep (a : Annuli) {O : Set P} (ho : Flat O) (y : P) (i : ℕ)
    (hi : disk y (a.R i) ⊆ O) :
    Represents O (a.field y i) (torusField a (centre y) i) := by
  rw [torusField_centre]
  exact ho.rep ((a.supported y i).mono hi)

/-- Pairs of a field and its extension in one chart. -/
def torusPairs (O : Set P) : Submodule ℝ ((P → P) × SmoothField) where
  carrier := {p | Represents O p.1 p.2}
  zero_mem' := Represents.zero
  add_mem' := by rintro ⟨u,v⟩ ⟨x,y⟩ h k; exact Represents.add h k
  smul_mem' := by rintro c ⟨u,v⟩ h; exact Represents.smul h c

theorem torus_kernel {m : ℕ} (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ))) (O : Set P)
    (u : P → P) (v : SmoothField) (h : (u,v) ∈ torusPairs O) :
    (chartSpace O (lifted E hm)).mkQ u = 0 ↔ (E.mkQ.comp (realize m)) v = 0 := by
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact (Represents.mem h).trans (realize_mem_lifted hm v)

/-- A smooth compact stream in its own chart, periodized by extension by zero. -/
def testField {D : Set P} (f : Tests D) : SmoothField :=
  wrap (O := D) (u := LocalizedBoundary.Extension.field f.val)
    ⟨LocalizedBoundary.Extension.field_smooth f.property.1,
     f.property.2.1.of_isClosed_subset (isClosed_tsupport _) (WallEvolution.field_support _),
     (WallEvolution.field_support _).trans f.property.2.2,
     LocalizedBoundary.Extension.field_div f.property.1⟩

theorem testField_rep {D O : Set P} (ho : Flat O) (hd : D ⊆ O) (f : Tests D) :
    Represents O (LocalizedBoundary.Extension.field f.val) (testField f) :=
  ho.rep (u := LocalizedBoundary.Extension.field f.val)
    ⟨LocalizedBoundary.Extension.field_smooth f.property.1,
     f.property.2.1.of_isClosed_subset (isClosed_tsupport _) (WallEvolution.field_support _),
     (WallEvolution.field_support _).trans (f.property.2.2.trans hd),
     LocalizedBoundary.Extension.field_div f.property.1⟩

end SingleControl.Theorems.Scales
