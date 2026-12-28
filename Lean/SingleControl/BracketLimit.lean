module
public import SingleControl.Iterate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform convergence at all subdivision times -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set Filter Real Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

def mesh (T : ℝ) (n : ℕ) := √(T / (n:ℝ))

variable {L B T : ℝ}

theorem mesh_small (T : ℝ) : Tendsto (mesh T) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => T / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Real.sqrt_zero] using! ht.sqrt

theorem mesh_end (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*(mesh T n)^2 = T := by
  rw [mesh,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem mesh_budget (hT : 0 ≤ T) (L B : ℝ) :
    Tendsto (fun n => budget L ((mesh T n)^2) (0+B*mesh T n) n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => T*(B*mesh T n)*exp (T*L)) atTop (𝓝 0) := by
    simpa using (((mesh_small T).const_mul B).const_mul T).mul_const (exp (T*L))
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [budget,mesh_end hT hn,zero_add]

variable {K D E : Set Plane} {ψ φ χ : Plane → ℝ}
    (g : Extension.Flow K ψ) (h : Extension.Flow D φ) (q : Extension.Flow E χ)

theorem uniform (hT : 0 ≤ T) {C : Set Plane} {R ε : ℝ}
    (hc : ∀ x ∈ C, ∀ t ∈ Icc 0 T, ‖q.Φ t x‖ ≤ R ∧
      commutator g.Z h.Z (q.Φ t x) = q.Z (q.Φ t x))
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ C, ∀ i ≤ n,
      dist (run (word g h) (mesh T n) x i) (q.Φ (i*(T/n)) x) < ε := by
  obtain ⟨M,L,hM,hL,hu,hl⟩ := word_data g h (R+1)
  obtain ⟨N,hN,hv⟩ := target q (isCompact_closedBall (0:Plane) (R+1))
  filter_upwards [eventually_gt_atTop 0,(mesh_small T).eventually (gt_mem_nhds zero_lt_one),
    (mesh_budget hT L (M+N)).eventually (gt_mem_nhds (lt_min zero_lt_one he))]
    with n hn hs hb
  have hs' : mesh T n ∈ Icc (0:ℝ) 1 := ⟨sqrt_nonneg _,hs.le⟩
  have hb' := lt_min_iff.mp hb
  intro x hx i hi
  have H := track q hu hv hl hL le_rfl hM hN hs' hb'.1.le (x := x)
  rw [mesh_end hT hn] at H
  have H' := H (fun t ht => ⟨(hc x hx t ht).1,le_of_eq (dist_eq_zero.mpr (hc x hx t ht).2)⟩) i hi
  rw [← sq_sqrt (show 0 ≤ T/(n:ℝ) by positivity)]
  exact H'.trans_lt ((budget_mono hL (sq_nonneg _)
    (add_nonneg le_rfl (mul_nonneg (add_nonneg hM hN) hs'.1)) hi).trans_lt hb'.2)

end SingleControl.Bracket
