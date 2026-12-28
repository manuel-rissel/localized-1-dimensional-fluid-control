module
public import SingleControl.Theorems.Reflection
public import SingleControl.HeightTopology
public import SingleControl.OutletExample

/-! # Placement and parity with local observations -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Inlet SingleControl.HeightTopology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c} {φ : ℝ → ℝ}

theorem steering_iff (dom : Domain Ω Γ) (ht : Trace c φ) (ho : Overlap p φ) :
    Steering p φ ↔ Reflection.Steering p φ :=
  (theorem_7_1 dom ht ho).2.1.symm.trans (Reflection.reflection_criterion dom ht ho).2.1

theorem axis_criterion (dom : Domain Ω Γ) (ht : Trace c φ) (ho : Overlap p φ) :
    Steering p φ ↔ ¬ (reverses (midpointReflection c) c ∧ evenPair p φ) :=
  (steering_iff dom ht ho).trans (HeightTopology.axis_criterion dom ht ho)

theorem asymmetric_outlet (dom : Domain Ω Γ) (ht : Trace c φ) (ho : Overlap p φ)
    (ha : OutletAsymmetric p) : Steering p φ :=
  (axis_criterion dom ht ho).mpr (fun h => ha h.2.2.1)
def EveryPlacement (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ {Ω' Γ' : Set Plane}, Domain Ω' Γ' → ∀ {d : Arcs Ω' Γ'}, ∀ q : Densities d,
    d.L = c.L → d.e-d.d = c.e-c.d → q.u = p.u →
    (∀ x, q.v (x + d.d - c.d) = p.v x) → Steering q φ

theorem every_placement_iff (ht : Trace c φ) (ho : Overlap p φ) :
    EveryPlacement p φ ↔ ¬ evenPair p φ := by
  rw [← HeightTopology.every_placement_iff ht ho]
  have he {Ω' Γ' : Set Plane} (dom : Domain Ω' Γ') {d : Arcs Ω' Γ'}
      (q : Densities d) (hL : d.L = c.L) (hu : q.u = p.u) :
      Steering q φ ↔ Reflection.Steering q φ := by
    apply steering_iff dom ⟨ht.smooth,fun x hx => ht.off x (by rwa [hL] at hx)⟩
    unfold Overlap
    rw [hL, hu]
    exact ho
  constructor
  · intro h Ω' Γ' dom d q hL hd hu hv
    exact (he dom q hL hu).mp (h dom q hL hd hu hv)
  intro h Ω' Γ' dom d q hL hd hu hv
  exact (he dom q hL hu).mpr (h dom q hL hd hu hv)

theorem universal_inlet (dom : Domain Ω Γ) (ha : Asymmetric p) (hp : NoPlateau p)
    (ht : Trace c φ) (hn : φ ≠ 0) : Steering p φ :=
  (inlet_test dom ht (ha.test hp ht hn)).2

theorem monotone_inlets (dom : Domain Ω Γ) (ht : Trace c φ) (hn : φ ≠ 0)
    (hm : StrictMonoOn (p.u / r.u) (Ioo 0 c.L) ∨ StrictAntiOn (p.u / r.u) (Ioo 0 c.L)) :
    Steering p φ ∨ Steering r φ :=
  (monotone_ratio ht hn hm).imp (fun h => (inlet_test dom ht h).2)
    (fun h => (inlet_test dom ht h).2)

open OutletExample Reflection in
/-- The disk with the same inlet and spin before and after the outlet shift. -/
theorem moving_outlet :
    ¬ Theorems.Steering original spin ∧ Theorems.Steering shifted spin := by
  constructor
  · intro h
    exact (noReflection_iff.mp ((h.2.from_rest Chart.disk_domain).noReflection spin_trace))
      ⟨_,left_symmetric⟩
  exact (theorem_7_1 Chart.disk_domain moved_trace overlap).2.1.mp no_moved_mirror

end SingleControl.Theorems
