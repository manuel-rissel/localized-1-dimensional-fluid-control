module
public import Boundary.DiscWall

/-!
# Trace of any wall chart on the real axis

The interior parametrization fixes the entire trace by continuity,
including points outside the chosen control subarc.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial HalfPlane Complex
open scoped Topology

variable {Ω Γ : Set Plane} {d : DiscMap Ω} {c : Chart Ω Γ}

theorem WallExtension.realAxis (a : WallExtension d c) (hd : d.RegularBoundary) :
    (∀ t : ℝ, a.F (t,0) ∈ frontier Ω) ∧ Function.Injective (fun t : ℝ => a.F (t,0)) := by
  obtain ⟨f,hf,ha,hb,_⟩ := hd
  obtain ⟨q,hq,hqe⟩ := cayley_extend a.phase
  have hc : Continuous (realChart (f ∘ q)) :=
    plane.continuous.comp ((hf.continuous.comp hq.continuous).comp plane.symm.continuous)
  have he : EqOn a.F (realChart (f ∘ q)) upper := by
    intro z hz
    have hm : 0 < (plane.symm z).im := by
      simpa [plane] using (show 0 < z.2 from hz)
    rw [a.extend hz,realChart,Function.comp_apply,hqe _ hm.le,
      ha ((cayley_bij a.unitPhase).mapsTo hm)]
    rfl
  have ht (t : ℝ) : a.F (t,0) = plane (f (cayley a.phase t)) := by
    have hm : ((t,0) : Plane) ∈ closure upper := by
      have hlim : Tendsto (fun r : ℝ => (t,r)) (𝓝[>] 0) (𝓝 (t,0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.prodMk continuousAt_id)
      exact mem_closure_of_tendsto hlim self_mem_nhdsWithin
    have hp : plane.symm (t,0) = (t:ℂ) := by
      apply plane.injective
      rw [plane.apply_symm_apply]
      rfl
    rw [he.closure a.regular.continuous hc hm,realChart,Function.comp_apply,hp,hqe _ (by simp)]
  have hs (t : ℝ) : cayley a.phase t ∈ Metric.sphere (0:ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (boundary_norm a.unitPhase t)
  constructor
  · intro t
    rw [ht]
    exact hb.mapsTo (hs t)
  intro x y hxy
  dsimp only at hxy
  rw [ht,ht] at hxy
  have hn : a.phase ≠ 0 := norm_pos_iff.mp (by rw [a.unitPhase]; norm_num)
  have hd := (div_eq_div_iff (closed_den (z := x) (by simp)) (closed_den (z := y) (by simp))).mp
    (mul_left_cancel₀ hn (hb.injOn (hs x) (hs y) hxy))
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (2:ℂ)*I ≠ 0 from mul_ne_zero two_ne_zero Complex.I_ne_zero)
  linear_combination hd

end LocalizedBoundary
