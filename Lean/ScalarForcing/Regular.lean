module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Reduction

/-! # Regularity, pressure and uniqueness for the scalar control -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing
open Set MeasureTheory Registry
open MomentumPressure (FullMomentum)
open AdjointScalar (scalars)

/-- Energy solution with positive-time Sobolev regularity, velocity
uniqueness and pressure normalized against the constant spatial test.
Pressure uniqueness is asserted almost everywhere for each smooth test. -/
def FullSolution (ν T : ℝ) (r : ℕ) (x : L2) (h u : ℝ → L2) : Prop :=
  Solution ν T x h u ∧
    (∀ w, Solution ν T x h w → EqOn u w (Icc 0 T)) ∧
    DelayedBounds.Regular (max 2 r) T u ∧
    ∃ p : ℝ → scalars →ₗ[ℝ] ℝ, FullMomentum ν T u h p ∧
      ∀ p', FullMomentum ν T u h p' →
        ∀ q, (fun t => p t q) =ᵐ[volume.restrict (Icc 0 T)] (fun t => p' t q)

theorem full_solution {ν T : ℝ} {r : ℕ} {x : L2} {h u : ℝ → L2}
    (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T h)
    (hu : Solution ν T x h u) : FullSolution ν T r x h u := by
  obtain ⟨p,hp⟩ := MomentumPressure.reconstruct hu (ForcedMean.integrable_force hf.1)
  exact ⟨hu,fun _ hw => EnergyComparison.unique hν hT hf hu hw,
    EnergyComparison.regular hν hT hf hu,p,hp,fun _ hp' => hp.unique_test hp' hT.le⟩

/-- The same fixed profile controls the unique energy solution with
pressure. Off the prescribed final interval the force equals f. -/
def RegularStatement (ω : Set Torus) : Prop :=
  ∃ W : C(Torus, Plane), IsProfile ω W ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ x y : L2, Velocity x → Velocity y → MemHs r y →
    mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
    ∀ δ : ℝ, 0 < δ → δ < T →
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo (T-δ) T ∧
      (∀ t ≤ T-δ, f t + α t • toL2 W = f t) ∧
      ∃ u : ℝ → L2, FullSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        Terminal r ε E (u T) y

theorem regular_of_statement {ω : Set Torus} (h : Statement ω) : RegularStatement ω := by
  obtain ⟨W,hW,hctrl⟩ := h
  refine ⟨W,hW,?_⟩
  intro ν T hν hT r f hf x y hx hy hr hm ε hε E hE δ hd hlt
  obtain ⟨α,hα,hk,hs,u,hu,ht⟩ := hctrl ν T hν hT r f hf x y hx hy hr hm ε hε E hE δ hd hlt
  have hf' := EnergyComparison.prescribed_add_profile hf hW.1 hα.continuous
  refine ⟨α,hα,hk,hs,?_,u,full_solution hν hT hf' hu,ht⟩
  intro t htd
  have hz : α t = 0 := by
    by_contra hn
    exact htd.not_gt (hs (subset_tsupport _ hn)).1
  rw [hz,zero_smul,add_zero]

end ControlFoundations.ScalarForcing
