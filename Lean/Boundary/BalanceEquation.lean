module

public import Boundary.Balance

/-!
# From the scalar weak formulation to the energy balance

The weak equation uses a fixed smooth spatial test. The common velocity
field acts by pointwise multiplication. Its operator norm is square
integrable in fast time. The datum F remains in physical time.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter Spatial
open scoped Topology InnerProductSpace

variable {Ω : Set Plane} {ν b S δ : ℝ} {F : ℝ → H Ω}
    {z : ℝ → Scalar Ω} {G : ℝ → H Ω}
    {D : ℝ → Scalar Ω →L[ℝ] H Ω}

/-- Integrated weak equation with the physical force and the prescribed drift. -/
structure WeakDirichlet (ν b S δ : ℝ) (F : ℝ → H Ω) (D : ℝ → Scalar Ω →L[ℝ] H Ω)
    (z : ℝ → Scalar Ω) (G : ℝ → H Ω) : Prop where
  continuous : ContinuousOn z (Icc 0 S)
  gradient : ∀ᵐ t ∂volume.restrict (Icc 0 S), DirichletGraph (z t) (G t)
  dissipation : MemLp G 2 (volume.restrict (Icc 0 S))
  drift : ∀ᵐ t ∂volume.restrict (Icc 0 S), DriftMultiplier (D t)
  bound : MemLp D 2 (volume.restrict (Icc 0 S))
  equation : ∀ q : TestSpace Ω, ∀ t ∈ Icc 0 S, ⟪q.val, z t - z 0⟫_ℝ =
    ∫ s in (0:ℝ)..t, ⟪testGrad Ω q, D s (z s)⟫_ℝ -
      δ * ν * ⟪testGrad Ω q, G s⟫_ℝ -
      δ * ⟪F (fastTime b S δ s),turnField Ω (testGrad Ω q)⟫_ℝ

theorem WeakDirichlet.transport (h : WeakDirichlet ν b S δ F D z G) :
    MemLp (fun t => D t (z t)) 2 (volume.restrict (Icc 0 S)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  have he : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × Scalar Ω => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine h.bound.of_le_mul (c := M) (he.comp_aestronglyMeasurable
    (h.bound.aestronglyMeasurable.prodMk
      (h.continuous.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((D t).le_opNorm (z t)).trans
    ((mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem pairing_turnField (g f : H Ω) : ⟪g,turnField Ω f⟫_ℝ = -⟪f,turnField Ω g⟫_ℝ := by
  rw [real_inner_comm (turnField Ω g) f, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [turnField_ae f, turnField_ae g] with x hx hy
  rw [hx, hy, inner_turn]

theorem WeakDirichlet.parabolic (h : WeakDirichlet ν b S δ F D z G)
    (hforce : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S))) :
    Parabolic ν b S δ F z G := by
  let A (t : ℝ) : H Ω := D t (z t) - (δ*ν) • G t + δ • turnField Ω (F (fastTime b S δ t))
  have hf : MemLp (fun t => turnField Ω (F (fastTime b S δ t))) 2
      (volume.restrict (Icc 0 S)) := by
    refine hforce.of_le ((turnField Ω).continuous.comp_aestronglyMeasurable
      hforce.aestronglyMeasurable) ?_
    exact Eventually.of_forall (fun t => (turnField_norm _).le)
  have ha : MemLp A 2 (volume.restrict (Icc 0 S)) :=
    (h.transport.sub (h.dissipation.const_smul (δ*ν))).add (hf.const_smul δ)
  have hp (q : TestSpace Ω) (t : ℝ) : ⟪testGrad Ω q, A t⟫_ℝ =
      ⟪testGrad Ω q, D t (z t)⟫_ℝ - δ * ν * ⟪testGrad Ω q, G t⟫_ℝ -
        δ * ⟪F (fastTime b S δ t),turnField Ω (testGrad Ω q)⟫_ℝ := by
    unfold A
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      pairing_turnField, mul_neg, sub_eq_add_neg]
    ring
  refine ⟨h.continuous,h.gradient,h.dissipation,A,ha,?_,?_⟩
  · intro q t ht
    have hi : IntervalIntegrable A volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (IntegrableOn.mono_set (ha.integrable (by norm_num)) (Icc_subset_Icc le_rfl ht.2))
    have hc : (∫ s in (0:ℝ)..t, ⟪testGrad Ω q,A s⟫_ℝ) =
        ⟪testGrad Ω q, ∫ s in (0:ℝ)..t, A s⟫_ℝ :=
      (innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi
    rw [h.equation q t ht, ← hc]
    exact intervalIntegral.integral_congr (fun x _ => (hp q x).symm)
  · filter_upwards [h.drift] with t ht
    exact ⟨D t, ht, fun q => hp q t⟩

end LocalizedBoundary
