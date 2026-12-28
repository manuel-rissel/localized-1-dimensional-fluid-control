module
public import SingleControl.AppendixEstimatesOrder

/-! Comparison with smooth barriers for energy solutions. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Wall.Kinetic SingleControl.DriftCompare SingleControl.AppendixWall
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {φ : Plane → ℝ} {x : Plane}

theorem positive_test {u : Scalar Ω} {V : H Ω} (p : Interior u V)
    (dom : Domain Ω Γ) (hwall : NonpositiveTrace u)
    {B : Scalar Ω →L[ℝ] H Ω} (hb : DriftMultiplier B) (hk : 0 ≤ κ) :
    ∃ P : H Ω, DirichletGraph (Lp.posPart u) P ∧ ‖P‖ ≤ ‖V‖ ∧
      ⟪P,B u - κ • V⟫_ℝ ≤ 0 := by
  obtain ⟨P,hp⟩ := hwall
  have he := positive_gradient dom.isOpen p hp
  refine ⟨P,hp,Lp.norm_le_norm_of_ae_le ?_,?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
    split <;> simp
  rw [inner_sub_right,real_inner_smul_right,hb.positive_cancel hp he,sub_nonpos]
  apply mul_nonneg hk
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [he] with x hx
  rw [hx]
  split
  · exact real_inner_self_nonneg
  simp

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
theorem Path.barrier (p : Path κ S D z W) (dom : Domain Ω Γ) (hk : 0 ≤ κ)
    (hS : 0 ≤ S) {Q R : ℝ → Scalar Ω} {G : ℝ → H Ω}
    (hQ : ContinuousOn Q (Icc 0 S))
    (hG : MemLp G 2 (volume.restrict (Icc 0 S)))
    (hR : MemLp R 2 (volume.restrict (Icc 0 S)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) S), Interior (Q t) (G t))
    (he : ∀ q : TestSpace Ω, ∀ t ∈ Icc 0 S, ⟪q.val,Q t - Q 0⟫_ℝ =
      ⟪testGrad Ω q, ∫ s in (0 : ℝ)..t, D s (Q s) - κ • G s⟫_ℝ +
      ⟪q.val, ∫ s in (0 : ℝ)..t, R s⟫_ℝ)
    (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x ≤ Q 0 x)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) S), NonpositiveTrace (z t - Q t))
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
    refine hdiff.nonpositive hS (p.continuous.sub hQ) (p.flux.sub hA)
      (p.dissipation.sub hG) ?_ ?_
    · filter_upwards [hs,p.gradient,hg,hb,p.drift] with t ht h₁ h₂ h₃ h₄
      obtain ⟨P,hP,hnorm,hcancel⟩ := positive_test (subtract h₁ h₂) dom h₃ h₄ hk
      refine ⟨P,hP,hnorm,le_trans ?_ hcancel⟩
      obtain ⟨_, hψ⟩ := hB (R t)
      have hn : ⟪P,B (R t)⟫_ℝ ≤ 0 := by
        rw [hP.energy_test hψ]
        exact neg_nonpos.mpr (excess_pairing ht)
      simp only [Pi.sub_apply, A, F, map_sub, smul_sub, inner_sub_right]
      linarith only [hn]
    · filter_upwards [hi, Lp.coeFn_sub (z 0) (Q 0)] with x hx hsub
      simpa only [Pi.sub_apply, hsub, sub_nonpos] using hx
  filter_upwards [hcomp, Lp.coeFn_sub (z S) (Q S)] with x hx he
  simpa only [Pi.sub_apply, he, sub_nonpos] using hx

end SingleControl.AppendixEstimates.Passage
