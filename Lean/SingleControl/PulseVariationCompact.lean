module

public import SingleControl.PulseVariationGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L² compactness of bounded coefficients of bounded variation

Values on a sufficiently fine grid have a finite net inside their
bounded finite-dimensional range. Choosing one function per grid centre
gives a finite net in L² by the telescoping estimate.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory

variable {T B V : ℝ}

private theorem choose_grid (hT : 0 ≤ T) (hB : 0 ≤ B) (hV : 0 ≤ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ η : ℝ, N*δ = T ∧ 0 ≤ δ ∧ 0 < η ∧
      2*B * (δ * (V+V) + T*η) < ε^2 := by
  let Q := 2*B*(V+V+T)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let η := ε^2/(Q+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (T/η)
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨N,T/N,η,mul_div_cancel₀ _ hn.ne',by positivity,hη,?_⟩
  have he : T/N ≤ η := (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hN).le)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right he (add_nonneg hV hV)) (le_refl (T*η)))
    (by positivity : 0 ≤ 2*B)).trans_lt ?_
  have hf : η*(Q+1) = ε^2 := div_mul_cancel₀ _ (by positivity)
  unfold Q at hf
  linarith

theorem variation_compact (hT : 0 ≤ T) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (F : ℕ → Lp ℝ 2 (volume.restrict (Icc 0 T))) (u : ℕ → ℝ → ℝ)
    (hu : ∀ n, F n =ᵐ[volume.restrict (Icc 0 T)] u n)
    (hb : ∀ n, ∀ t ∈ Icc 0 T, |u n t| ≤ B) (hv : ∀ n, Variation T V (u n)) :
    IsCompact (closure (range F)) := by
  classical
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N,δ,η,he,hδ,hη,hs⟩ := choose_grid hT hB hV hε
  let a (n : ℕ) (k : Fin N) := u n (k.val * δ)
  have hsub : range a ⊆ {x : Fin N → ℝ | ∀ i, x i ∈ Icc (-B) B} := by
    rintro _ ⟨n,rfl⟩ k
    have hk : (k.val : ℝ) * δ ≤ T := by
      rw [← he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) hδ
    exact abs_le.mp (hb n _ ⟨by positivity,hk⟩)
  have hc := (isCompact_pi_infinite (fun _ : Fin N => isCompact_Icc
    (a := -B) (b := B))).totallyBounded.subset hsub
  obtain ⟨s,hss,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded hc η hη
  have := hfin.fintype
  choose r hr using fun y : s => (show ∃ m, a m = y.val from hss y.property)
  refine ⟨range (fun y : s => F (r y)),finite_range _,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcov (mem_range_self n))
  obtain ⟨hy',hd⟩ := mem_iUnion.mp hy
  let z : s := ⟨y,hy'⟩
  let m := r z
  have hd' : dist (a n) (a m) < η := by rw [show a m = y from hr z]; exact hd
  refine mem_iUnion.mpr ⟨F m,mem_iUnion.mpr ⟨mem_range_self z,Metric.mem_ball.mpr ?_⟩⟩
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hε.le,Lp.norm_sq_eq_integral_norm_sq]
  have ha : (fun t => ‖(F n - F m) t‖^2) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => ‖u n t - u m t‖^2) := by
    filter_upwards [Lp.coeFn_sub (F n) (F m),hu n,hu m] with t ht hn hm
    rw [ht,Pi.sub_apply,hn,hm]
  have hi : Integrable (fun t => ‖(F n - F m) t‖^2) (volume.restrict (Icc 0 T)) := by
    simpa using (Lp.memLp (F n-F m)).integrable_norm_rpow (by norm_num) (by norm_num)
  rw [integral_congr_ae ha]
  refine (grid_difference he hδ hB (hb n) (hb m) (hv n) (hv m) (hi.congr ha) ?_).trans_lt hs
  intro k
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (a n) (a m) k).trans hd'.le

end SingleControl.Pulse.Cartesian
