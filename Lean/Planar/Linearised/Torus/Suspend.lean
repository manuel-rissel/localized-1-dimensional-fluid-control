module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.MovingFlow
public import FlowAnalysis.Periodization
public import ControlFoundations.PeriodicData

/-! # Suspension of a smooth, space-time periodic velocity

On a compact fundamental prism the field and its first two derivatives
are bounded. Translating the derivatives gives global bounds and permits
use of the complete smooth flow in space-time. Only the spatial shifts
are needed in descending that flow to the physical torus.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set FlowAnalysis ControlFoundations.Registry
open FlowAnalysis.Periodization (Lattice shift)
open Planar.Interior.Passage Planar.Interior.SmoothFlow
open scoped ContDiff NNReal

private def repeats {F : Type} (g : ℝ × Plane → F) : Prop :=
  ∀ (p : ℝ × Plane) (k : ℤ) (n : Lattice), g (p + (k * period,shift period n)) = g p

private theorem prism_bound {F : Type} [NormedAddCommGroup F] {g : ℝ × Plane → F}
    (hg : Continuous g) (hp : repeats g) : ∃ M : ℝ≥0, ∀ p, ‖g p‖ ≤ M := by
  have hK : IsCompact (Icc 0 period ×ˢ Periodization.cell period) :=
    isCompact_Icc.prod (Periodization.isCompact_cell period)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M.toNNReal, fun p => ?_⟩
  let k := ⌊p.1 / period⌋
  let n := (⌊p.2.1 / period⌋,⌊p.2.2 / period⌋)
  let a := ((k : ℝ) * period,shift period n)
  have ht : p.1 - k * period ∈ Icc 0 period :=
    ⟨Int.sub_floor_div_mul_nonneg _ period_pos,(Int.sub_floor_div_mul_lt _ period_pos).le⟩
  have hb := hM (p - a) ⟨ht,Periodization.representative_mem_cell period_pos p.2⟩
  have he : g (p - a + a) = g (p - a) := hp _ k n
  rw [sub_add_cancel] at he
  rw [he]
  exact hb.trans (Real.le_coe_toNNReal _)

private theorem derivative_repeats {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Plane → F} (hp : repeats g) : repeats (fderiv ℝ g) := by
  intro p k n
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext fun q => hp q k n

private theorem prism_lipschitz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Plane → F} (hg : ContDiff ℝ ∞ g) (hp : repeats g) :
    ∃ K : ℝ≥0, LipschitzWith K g := by
  obtain ⟨K,hK⟩ := prism_bound (hg.continuous_fderiv (by simp)) (derivative_repeats hp)
  exact ⟨K,lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp))
    (fun p => NNReal.coe_le_coe.mp (hK p))⟩

/-- The suspension has unit time component. Its spatial trajectories
commute with every physical lattice translation, for either time order. -/
theorem periodic_suspension (U : ℝ → Plane → Plane) (hu : ContDiff ℝ ∞ (Function.uncurry U))
    (ht : Function.Periodic U period) (hx : ∀ r x n, U r (x + shift period n) = U r x) :
    ∃ Z : VectorField (ℝ × Plane), (∀ p, (Z.value p).1 = 1) ∧
      (∀ r x, (Z.value (r,x)).2 = U r x) ∧
      ∀ r b x n, motionMap Z r b (x + shift period n) = motionMap Z r b x + shift period n := by
  let g : ℝ × Plane → ℝ × Plane := fun p => (1,U p.1 p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk hu
  have hp : repeats g := by
    intro p k n
    simp only [g, Prod.fst_add, Prod.snd_add, hx, ht.int_mul k p.1]
  obtain ⟨M,hM⟩ := prism_bound hg.continuous hp
  obtain ⟨K,hK⟩ := prism_lipschitz hg hp
  obtain ⟨L,hL⟩ := prism_lipschitz (hg.fderiv_right (m := ∞) (by simp)) (derivative_repeats hp)
  let Z : VectorField (ℝ × Plane) := ⟨g,hg,M,K,L,hM,hK,hL⟩
  refine ⟨Z,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro r b x n
  have he (p : ℝ × Plane) : g (p + (0,shift period n)) = g p := by
    simp only [g, Prod.fst_add, Prod.snd_add, add_zero, hx]
  have hf : flow Z (r-b) ((b,x) + (0,shift period n)) =
      flow Z (r-b) (b,x) + (0,shift period n) :=
    BoundedLipschitzFlow.flow_translation g M K hK hM _ he _ _
  simpa only [Prod.mk_add_mk,add_zero,Prod.snd_add,motionMap] using congrArg Prod.snd hf

end Planar.Linearised.Periodic
