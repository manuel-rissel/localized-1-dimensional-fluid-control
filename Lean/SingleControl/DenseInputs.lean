module
public import SingleControl.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compact reconstruction, uniformly in the incident vorticity -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter LocalizedBoundary
open scoped Topology InnerProductSpace

variable {Ω : Set (ℝ × ℝ)} {Y F : Type} [MeasurableSpace Y] {ν : Measure Y}
    {r s : Y → ℝ × ℝ} {A : Set ((ℝ × ℝ) → (ℝ × ℝ))}
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem dense_inputs {K : Vorticity Ω →L[ℝ] F} {T : Vorticity Ω →L[ℝ] Vorticity Ω}
    {S : ℕ → Vorticity Ω →L[ℝ] Vorticity Ω}
    (ho : IsOpen Ω) (hT : ‖T‖ ≤ 1) (hS : ∀ i, ‖S i‖ ≤ 1)
    (hc : ∀ x : TestSpace Ω, Tendsto (fun n => K (S n x.val)) atTop (𝓝 (K (T x.val))))
    {C : Set (Vorticity Ω)} (hC : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ C, ‖K (S n x - T x)‖ < ε := by
  let δ := ε / (4*(‖K‖+1))
  have hp : 0 < 4*(‖K‖+1) := by positivity
  have hd : 0 < δ := div_pos he hp
  have heq : δ * (4*(‖K‖+1)) = ε := div_mul_cancel₀ ε hp.ne'
  let U (x : TestSpace Ω) := Metric.ball x.val δ
  have hcov : C ⊆ ⋃ x, U x := by
    intro x _
    obtain ⟨y,hy⟩ := (testSpace_dense ho).exists_dist_lt x hd
    exact mem_iUnion.mpr ⟨y,hy⟩
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  have hevt : ∀ᶠ n in atTop, ∀ y ∈ t, dist (K (S n y.val)) (K (T y.val)) < ε/2 :=
    (eventually_all_finset t).mpr fun y _ => Metric.tendsto_nhds.mp (hc y) _ (half_pos he)
  filter_upwards [hevt] with n hn
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  change dist x y.val < δ at hxy
  have hb (P : Vorticity Ω →L[ℝ] Vorticity Ω) (hP : ‖P‖ ≤ 1) :
      dist (K (P x)) (K (P y.val)) ≤ ‖K‖ * δ := by
    rw [dist_eq_norm,← map_sub,← map_sub]
    apply (K.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [dist_eq_norm] at hxy
    exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hxy.le)
  rw [map_sub,← dist_eq_norm]
  apply (dist_triangle4 _ (K (S n y.val)) (K (T y.val)) _).trans_lt
  rw [dist_comm (K (T y.val))]
  linarith [hb _ (hS n),hb _ hT,hn y hy]

end SingleControl.Grid
