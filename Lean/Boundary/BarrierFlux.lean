module
public import Boundary.WallMaximum
public import Boundary.WallDifference

/-!
# Comparison with a scalar barrier

The weak Dirichlet inverse converts the scalar remainder into a flux.
Testing the excess equation with its positive part then pairs the
remainder with that positive part. Its sign is needed only where
the solution exceeds the proposed barrier.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {κ S : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}

private theorem excess_pairing {u v r : Scalar Ω}
    (hs : ∀ᵐ x ∂volume.restrict Ω, v x < u x → 0 ≤ r x) :
    0 ≤ ⟪Lp.posPart (u-v), r⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hs, Lp.coeFn_posPart (u-v), Lp.coeFn_sub u v] with x hx hp he
  rw [hp, he, Pi.sub_apply, Real.inner_apply]
  rcases lt_or_ge (v x) (u x) with h | h
  · exact mul_nonneg (le_max_right _ _) (hx h)
  · simp [max_eq_right (sub_nonpos.mpr h)]

/-- A barrier can have a signed remainder away from the positive excess. -/
theorem WallPath.barrier (p : WallPath κ S D z W f) (dom : Domain Ω Γ) (hk : 0 ≤ κ)
    (hS : 0 ≤ S) {Q R : ℝ → Scalar Ω} {G : ℝ → H Ω} {g : ℝ → Plane → ℝ}
    (hQ : ContinuousOn Q (Icc 0 S))
    (hG : MemLp G 2 (volume.restrict (Icc 0 S)))
    (hR : MemLp R 2 (volume.restrict (Icc 0 S)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) S), LiftGraph (Q t) (G t) (g t))
    (he : ∀ q : TestSpace Ω, ∀ t ∈ Icc 0 S, ⟪q.val,Q t - Q 0⟫_ℝ =
      ⟪testGrad Ω q, ∫ s in (0 : ℝ)..t, D s (Q s) - κ • G s⟫_ℝ +
      ⟪q.val, ∫ s in (0 : ℝ)..t, R s⟫_ℝ)
    (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x ≤ Q 0 x)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) S), ∀ x ∈ frontier Ω, f t x ≤ g t x)
    (hs : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) S),
      ∀ᵐ x ∂volume.restrict Ω, Q t x < z t x → 0 ≤ R t x) :
    ∀ᵐ x ∂volume.restrict Ω, z S x ≤ Q S x := by
  obtain ⟨B, _, hB⟩ := weak_poisson_compact dom.isOpen dom.bounded
  let F := fun t => D t (Q t) - κ • G t
  let A := fun t => F t - B (R t)
  have hF : MemLp F 2 (volume.restrict (Icc 0 S)) :=
    (drift_memLp p.bound hQ).sub (hG.const_smul κ)
  have hA : MemLp A 2 (volume.restrict (Icc 0 S)) := hF.sub (B.comp_memLp' hR)
  have hflux : WeakFlux S Q A := by
    intro q t ht
    have hint {V : Type} [NormedAddCommGroup V] {v : ℝ → V}
        (h : MemLp v 2 (volume.restrict (Icc 0 S))) : IntervalIntegrable v volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (IntegrableOn.mono_set (h.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
    obtain ⟨_, hψ⟩ := hB (∫ s in (0 : ℝ)..t, R s)
    unfold A
    rw [he q t ht,
      intervalIntegral.integral_sub (hint hF) (hint (v := fun s => B (R s)) (B.comp_memLp' hR)),
      B.intervalIntegral_comp_comm (hint hR), inner_sub_right, hψ.equation, sub_neg_eq_add]
  have hdiff := p.equation.sub hflux p.flux hA
  have hcomp : ∀ᵐ x ∂volume.restrict Ω, (z-Q) S x ≤ 0 := by
    refine maximum_with_source (f := fun t x => f t x - g t x) dom hk hS (p.flux.sub hA)
      hdiff (p.continuous.sub hQ) (p.dissipation.sub hG) ?_ p.drift ?_ ?_ ?_
    · filter_upwards [p.gradient, hg] with t h₁ h₂
      simpa only [Pi.sub_apply, neg_one_smul, neg_one_mul, sub_eq_add_neg] using
        h₁.add (h₂.smul (-1))
    · filter_upwards [hi, Lp.coeFn_sub (z 0) (Q 0)] with x hx hsub
      simpa only [Pi.sub_apply, hsub, sub_nonpos] using hx
    · filter_upwards [hb] with t ht using fun x hx => sub_nonpos.mpr (ht x hx)
    · filter_upwards [hs] with t ht
      intro P hP
      obtain ⟨_, hψ⟩ := hB (R t)
      have hn : ⟪P,B (R t)⟫_ℝ ≤ 0 := by
        rw [hP.energy_test hψ]
        exact neg_nonpos.mpr (excess_pairing ht)
      simp only [Pi.sub_apply, A, F, map_sub, smul_sub, inner_sub_right]
      linarith only [hn]
  filter_upwards [hcomp, Lp.coeFn_sub (z S) (Q S)] with x hx he
  simpa only [Pi.sub_apply, he, sub_nonpos] using hx

end LocalizedBoundary
