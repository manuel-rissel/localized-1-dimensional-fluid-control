module
public import SingleControl.HeightTopologyIndependent
public import SingleControl.HeightTopologyPlacement

/-! # Height, moment, parity and the choice of boundary profiles -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary SingleControl.Reflection
variable {φ : ℝ → ℝ}

/-- The outlet parameter is allowed to translate. Only its intrinsic
length and the density measured from the beginning of the arc are fixed. -/
def EveryPlacement (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ {Ω' Γ' : Set Plane}, Domain Ω' Γ' → ∀ {d : Arcs Ω' Γ'}, ∀ q : Densities d,
    d.L = c.L → d.e-d.d = c.e-c.d → q.u = p.u →
    (∀ x, q.v (x + d.d - c.d) = p.v x) → Steering q φ

theorem every_placement_iff (ht : Trace c φ) (ho : Overlap p φ) :
    EveryPlacement p φ ↔ ¬ evenPair p φ := by
  constructor
  · intro hs he
    exact Circle.obstructed ht he (hs (Circle.smooth (Circle.radius_pos c))
      (Circle.placed p) rfl rfl rfl (fun x => by
        change p.v (x+c.d-c.d) = _
        rw [add_sub_cancel_right]))
  intro he Ω' Γ' dom d q hL hd hu hv
  have ht' : Trace d φ := ⟨ht.smooth,fun x hx => ht.off x (by rwa [hL] at hx)⟩
  have ho' : Overlap q φ := by
    unfold Overlap
    rw [hL,hu]
    exact ho
  apply (axis_criterion dom ht' ho').mpr
  rintro ⟨_,hf,hg,hφ⟩
  rw [hL,hu] at hf
  rw [hL] at hφ
  refine he ⟨hf,fun x => ?_,hφ⟩
  rw [← hv,← hv x,← hg (x + d.d - c.d)]
  congr 1
  linarith

theorem moment_surjective (p : Densities c) : Function.Surjective (moment_map p) := by
  intro x
  refine ⟨(x / moment p p.u) • inlet p,?_⟩
  rw [map_smul]
  exact div_mul_cancel₀ _ (diagonal_neg p).ne

/-- The exceptional hyperplane is closed and its quotient is the real line. -/
theorem moment_hyperplane (p : Densities c) :
    IsClosed (LinearMap.ker (moment_map p) : Set (Signal c)) ∧
    Nonempty (((Signal c) ⧸ LinearMap.ker (moment_map p)) ≃ₗ[ℝ] ℝ) := by
  refine ⟨?_,⟨(moment_map p).quotKerEquivOfSurjective (moment_surjective p)⟩⟩
  exact isClosed_eq ((continuous_moment c).comp
    (continuous_const.prodMk continuous_id' : Continuous fun φ : Signal c => (p,φ))) continuous_const

/-- The tests are open and dense with the trace fixed even when the outlet varies. -/
theorem fixed_trace {φ : Signal c} (hn : φ ≠ 0) :
    (IsOpen {p : Densities c | HeightTest p φ} ∧ Dense {p : Densities c | HeightTest p φ}) ∧
    (IsOpen {p : Densities c | moment p φ ≠ 0} ∧ Dense {p : Densities c | moment p φ ≠ 0}) := by
  have hc : Continuous (fun p : Densities c => (p,φ)) := continuous_id'.prodMk continuous_const
  exact ⟨⟨(height_open c).preimage hc,fun p =>
    closure_mono (fun _ h => h.2) (height_closure p hn)⟩,
    (moment_open c).preimage hc,fun p => closure_mono (fun _ h => h.2) (moment_closure p hn)⟩

theorem dense_independent_trace (c : Arcs Ω Γ) :
    IsGδ {p : Densities c | Asymmetric p ∧ NoPlateau p} ∧
    Dense {p : Densities c | Asymmetric p ∧ NoPlateau p} :=
  ⟨(asymmetric_open c).isGδ.inter (noPlateau_gdelta c),
    fun p => closure_mono (fun _ h => h.2) (inlet_closure p)⟩

/-- Even with finitely many additional homogeneous constraints, simultaneous
failure leaves an infinite-dimensional subspace. Every nonzero member has
exactly the geometric obstruction of the normal component alone. -/
theorem joint_failure (dom : Domain Ω Γ) (p : Densities c) {n : ℕ}
    (L : Signal c →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ W : Submodule ℝ (Signal c), ¬ Module.Finite ℝ W ∧
      ∀ φ ∈ W, L φ = 0 ∧ moment p φ = 0 ∧ ¬ HeightTest p φ ∧
        (φ ≠ 0 → Overlap p φ ∧ (NoReflection p 0 ↔ LocalSaturation dom p φ) ∧
          (NoReflection p 0 ↔ Steering p φ) ∧ (NoReflection p 0 ↔ FromRest dom p φ)) := by
  obtain ⟨a,b,h⟩ := has_strip p
  obtain ⟨W,hi,hw⟩ := h.constraints L
  refine ⟨W,hi,fun φ hφ => ?_⟩
  obtain ⟨hl,hm,hh,ho,q,rfl⟩ := hw φ hφ
  exact ⟨hl,hm,hh,fun hn => ⟨ho hn,h.obstruction dom q (fun he => hn (he ▸ map_zero _))⟩⟩

end SingleControl.HeightTopology
