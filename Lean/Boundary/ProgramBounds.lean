module
public import Boundary.SignalBounds
public import Boundary.TransportContraction
public import Boundary.ColdStart

/-!
# Uniform bounds for a fixed control programme

The outgoing pulse is fixed once the duration and cycle count are fixed.
A common bound for the incoming wall values and the initial test also
bounds the terminal transport, independently of the choice of parameter
in the closed ball.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Metric Characteristics

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

theorem outgoing_bound (l : VorticityLift c) (S : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, |outgoing S n t * l.ζ y| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := S)).exists_bound_of_continuousOn
    (outgoing_smooth S n).continuous.continuousOn
  obtain ⟨C,hC⟩ := l.compact.exists_bound_of_continuous l.smooth.continuous
  refine ⟨max 0 (B*C),le_max_left _ _,?_⟩
  intro t ht y _
  rw [← Real.norm_eq_abs,norm_mul]
  exact le_max_of_le_right (mul_le_mul (hB t ht) (hC y) (norm_nonneg _)
    ((norm_nonneg _).trans (hB t ht)))

theorem program_bounds {flow : SteadyFlow c} {S : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E →ᵃ[ℝ] (Plane → ℝ)} (d : SwitchedData flow S) (hd : Coordinates flow S)
    (ha : ∀ q : E, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hc : Continuous (fun p : E × Plane => a p.1 p.2)) (l : VorticityLift c) (n : ℕ)
    {r : ℝ} (p : ℝ → closedBall (0 : E) r) (q : TestSpace Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ᵐ x ∂volume.restrict Ω, |q.val x| ≤ A) ∧
      (∀ δ t, ∀ y ∈ frontier Ω, |incoming (a (p δ)) S n t * l.ζ y| ≤ A) ∧
      (∀ δ, ∀ᵐ x ∂volume.restrict Ω, |d.terminal hd q.val ha n (p δ) x| ≤ A) := by
  obtain ⟨B,hB,hq⟩ := test_bound q
  obtain ⟨C,_,hs⟩ := signal_bounds c hc (fun u => (ha u).2) l n r
  have hA : 0 ≤ max B C := hB.trans (le_max_left _ _)
  have hinit : ∀ᵐ x ∂volume.restrict Ω, |q.val x| ≤ max B C :=
    hq.mono fun _ h => h.trans (le_max_left _ _)
  refine ⟨max B C,hA,hinit,?_,?_⟩
  · exact fun δ t y _ => le_max_of_le_right ((hs _ (p δ).property).1 t y)
  · intro δ
    exact d.terminal_bounded hd ha q.val n (p δ) hA hinit
      (fun t z => le_max_of_le_right ((hs _ (p δ).property).2 t z))

end LocalizedBoundary
