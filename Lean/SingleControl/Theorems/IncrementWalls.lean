module
public import SingleControl.Theorems.IncrementSignals
public import SingleControl.Theorems.IncrementBounded
public import SingleControl.Theorems.IncrementInitial

/-! # Finite instantaneous changes of the bounded-domain velocity -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Passage WallEvolution
open SingleControl.UniformReturn.Bounded
variable {Ω Γ : Set Plane} {l L R T a b ε : ℝ}
    {ι J : Type} [Fintype ι] [TopologicalSpace J] [CompactSpace J]
    {B : Set (Solenoidal Ω)}

theorem bounded_evolution (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l)
    (L R T : ℝ) : Evolution (clock dom w hl L R T) := by
  constructor
  · intro a s b has hsb q x
    have hν := hl.trans_le q.band.1
    have hab : Window T a b := ⟨has.1,has.2.1.trans hsb.2.1,hsb.2.2⟩
    exact (idle_end dom hl hab q x).unique
      ((idle_end dom hl has q x).merge (idle_end dom hl hsb q _) dom hν has hsb q.mem)
      dom hν hab q.mem
  · intro M ε hε
    obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
    have hc : 0 < factor dom l K T M R := Real.exp_pos _
    refine ⟨Real.sqrt (ε^2 / factor dom l K T M R),by positivity,?_⟩
    intro a b hab q x y hm hd
    have he := stability dom k hl hab q (idle_end dom hl hab q x) (idle_end dom hl hab q y) hm
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    refine he.trans_lt ?_
    rw [mul_comm,← lt_div_iff₀ hc]
    exact (Real.lt_sqrt dist_nonneg).mp hd

theorem bounded_schedule (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l)
    (hB : IsCompact B) (Z : C(J,Solenoidal Ω))
    (hz : ∀ j, Z j ∈ translations dom w hl L R T)
    {g : Response J (Solenoidal Ω) (Parameters Ω l L R T)}
    (h : Schedule (clock dom w hl L R T) a b g) (he : 0 < ε) :
    ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧ ∀ j, ∀ q : Parameters Ω l L R T,
      ∀ x ∈ B, ∃ y, End q.ν a b (Multiple.drive q.F w (u j)) x y ∧
        dist y (g j q (x + Z j)) < ε :=
  h.initial_signals (bounded_evolution dom w hl L R T)
    (bounded_solutions dom w hl L R T) hB Z hz he

end SingleControl.Theorems.Increments
