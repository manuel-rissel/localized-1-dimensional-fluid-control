module

public import Boundary.BalanceEquation

/-!
# Contraction for the same drift and body force

Subtract before applying the energy identity. The force drops out of the
difference, so approximation of the initial data costs only its L² error.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set Filter Spatial
open scoped Topology InnerProductSpace

variable {Ω : Set Plane} {ν b S δ : ℝ} {F : ℝ → H Ω}
  {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {D : ℝ → Scalar Ω →L[ℝ] H Ω}

theorem Spatial.DirichletGraph.sub {u v : Scalar Ω} {g k : H Ω}
    (hu : DirichletGraph u g) (hv : DirichletGraph v k) :
    DirichletGraph (u-v) (g-k) := by
  obtain ⟨q,hq,hg⟩ := hu
  obtain ⟨p,hp,hk⟩ := hv
  exact ⟨fun n => q n - p n, hq.sub hp, (hg.sub hk).congr (fun n => (map_sub _ _ _).symm)⟩

theorem WeakDirichlet.integrable_test (h : WeakDirichlet ν b S δ F D z G)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (q : TestSpace Ω) {t : ℝ} (ht : t ∈ Icc 0 S) :
    IntervalIntegrable (fun s => ⟪testGrad Ω q, D s (z s)⟫_ℝ -
      δ * ν * ⟪testGrad Ω q,G s⟫_ℝ - δ * ⟪F (fastTime b S δ s),turnField Ω (testGrad Ω q)⟫_ℝ)
      volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
  apply IntegrableOn.mono_set (t := Icc 0 S) _ (Icc_subset_Icc le_rfl ht.2)
  exact (((h.transport.integrable (by norm_num)).const_inner (testGrad Ω q)).sub
    (((h.dissipation.integrable (by norm_num)).const_inner (testGrad Ω q)).const_mul (δ*ν))).sub
    (((hf.integrable (by norm_num)).inner_const (turnField Ω (testGrad Ω q))).const_mul δ)

theorem WeakDirichlet.sub (hz : WeakDirichlet ν b S δ F D z G)
    (hv : WeakDirichlet ν b S δ F D v V)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S))) :
    WeakDirichlet ν b S δ 0 D (z-v) (G-V) := by
  refine ⟨hz.continuous.sub hv.continuous, ?_, hz.dissipation.sub hv.dissipation,
    hz.drift, hz.bound, ?_⟩
  · filter_upwards [hz.gradient,hv.gradient] with s hs ht using hs.sub ht
  intro q t ht
  have he : (z-v) t - (z-v) 0 = (z t - z 0) - (v t - v 0) := by
    simp only [Pi.sub_apply]; abel
  rw [he, inner_sub_right, hz.equation q t ht, hv.equation q t ht,
    ← intervalIntegral.integral_sub (hz.integrable_test hf q ht) (hv.integrable_test hf q ht)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Pi.sub_apply, Pi.zero_apply, map_sub, inner_sub_right, inner_zero_left]
  ring

theorem WeakDirichlet.contraction (hz : WeakDirichlet ν b S δ F D z G)
    (hv : WeakDirichlet ν b S δ F D v V)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (hν : 0 < ν) (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖z t - v t‖ ≤ ‖z 0 - v 0‖ := by
  have hf0 : MemLp (fun _ : ℝ => (0 : H Ω)) 2 (volume.restrict (Icc 0 S)) := memLp_const _
  have he := ((hz.sub hv hf).parabolic hf0).energy.balance t ht
  simp only [Pi.sub_apply, Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero,
    mul_zero, sub_zero] at he
  have hn : 0 ≤ ∫ s in (0:ℝ)..t, ‖G s - V s‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  exact le_of_sq_le_sq ((le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ 2 * δ * ν) hn)).trans_eq he) (norm_nonneg _)

end LocalizedBoundary
