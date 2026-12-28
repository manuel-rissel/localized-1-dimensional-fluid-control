module
public import SingleControl.Excursions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Clearance of the entire commutator word -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set Filter Real Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {K D E C U : Set Plane} {ψ φ χ : Plane → ℝ} {T ε : ℝ}
    (g : Extension.Flow K ψ) (h : Extension.Flow D φ) (q : Extension.Flow E χ)

theorem safe_word (hT : 0 ≤ T) (hc : IsCompact C) (hu : IsOpen U)
    (hq : ∀ x ∈ C, ∀ t ∈ Icc 0 T, q.Φ t x ∈ U ∧
      commutator g.Z h.Z (q.Φ t x) = q.Z (q.Φ t x)) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ C,
      dist (run (word g h) (mesh T n) x n) (q.Φ T x) < ε ∧
      ∀ i ≤ n, ∀ a b c d : ℝ,
        |a| ≤ mesh T n → |b| ≤ mesh T n → |c| ≤ mesh T n → |d| ≤ mesh T n →
        partialWord g h (run (word g h) (mesh T n) x i) a b c d ∈ U := by
  let J := (Icc 0 T) ×ˢ C
  let P := joint q '' J
  have hp : IsCompact P := (isCompact_Icc.prod hc).image q.joint.continuous
  have hi : P ⊆ U := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact (hq x hx t ht).1
  obtain ⟨r,hr,hs⟩ := hp.exists_cthickening_subset_open hu hi
  obtain ⟨R,hR⟩ := hp.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hne : ∀ x ∈ C, ∀ t ∈ Icc 0 T, q.Φ t x ∈ P :=
    fun x hx t ht => ⟨(t,x),⟨ht,hx⟩,rfl⟩
  have h₁ := uniform g h q hT (R := R) (C := C)
    (fun x hx t ht => ⟨hR _ (hne x hx t ht),(hq x hx t ht).2⟩) (lt_min he (half_pos hr))
  have h₂ : Tendsto (fun n => mesh T n * extent g h) atTop (𝓝 0) := by
    simpa using (mesh_small T).mul_const (extent g h)
  filter_upwards [h₁,h₂.eventually (gt_mem_nhds (half_pos hr)),eventually_gt_atTop 0]
    with n hn hsmall hn'
  intro x hx
  constructor
  · have h := (lt_min_iff.mp (hn x hx n le_rfl)).1
    rwa [mul_div_cancel₀ T (by positivity : (n:ℝ) ≠ 0)] at h
  intro i hii a b c d ha hb hc' hd
  have ht : (i:ℝ)*(T/n) ∈ Icc (0:ℝ) T := by
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hii : (i:ℝ) ≤ n)
      (by positivity : 0 ≤ T/(n:ℝ))).trans_eq (mul_div_cancel₀ _ (by positivity))
  apply hs
  apply mem_cthickening_of_dist_le _ _ _ _ (hne x hx _ ht)
  apply (dist_triangle _ (run (word g h) (mesh T n) x i) _).trans
  linarith [excursion g h (run (word g h) (mesh T n) x i) ha hb hc' hd,
    (lt_min_iff.mp (hn x hx i hii)).2]

end SingleControl.Bracket
