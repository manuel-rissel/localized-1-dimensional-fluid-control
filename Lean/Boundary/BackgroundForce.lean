module

public import Boundary.Background
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Mixed stresses as volume forces

Both mixed stresses test a weak derivative against a smooth matrix times
the momentum test. The product rule gives two bounded multipliers on L²,
one on the velocity and one on its derivative. Their adjoints give the
force without imposing a divergence constraint on either factor.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Background
open Spatial Set MeasureTheory
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane}

private theorem multiplier (dom : Domain Ω Γ) {F : Plane → Vec →L[ℝ] Vec} (hF : Continuous F) :
    ∃ A : H Ω →L[ℝ] H Ω, ∀ (v : H Ω) (f : Plane → Vec), ⇑v =ᵐ[volume.restrict Ω] f →
      ⇑(A v) =ᵐ[volume.restrict Ω] fun x => F x (f x) := by
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  have h : MemLp F ⊤ (volume.restrict Ω) := by
    apply memLp_top_of_bound hF.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx using hC x (subset_closure hx)
  let B := ContinuousLinearMap.id ℝ (Vec →L[ℝ] Vec)
  refine ⟨B.holderL (volume.restrict Ω) ⊤ 2 2 (h.toLp F), ?_⟩
  intro v f hv
  filter_upwards [B.coeFn_holder (r := 2) (h.toLp F) v, h.coeFn_toLp, hv] with x h₁ h₂ h₃
  exact h₁.trans (by rw [h₂, h₃]; rfl)

private theorem ofTest_ae (φ : Plane → Vec) (h : Continuous φ) (k : HasCompactSupport φ) :
    ⇑(ofTest Ω φ h k) =ᵐ[volume.restrict Ω] φ :=
  (h.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) k).coeFn_toLp

private theorem pair_inner (v : H Ω) {φ : Plane → Vec} (h : Continuous φ)
    (k : HasCompactSupport φ) :
    forcePair v φ = ⟪ofTest Ω φ h k, v⟫_ℝ := by
  rw [inner_ofTest]
  apply integral_congr_ae
  filter_upwards with x using real_inner_comm _ _

private theorem mixed_component (dom : Domain Ω Γ) (i : Fin 2)
    {F : Plane → Vec →L[ℝ] Vec} (hF : ContDiff ℝ ∞ F) :
    ∃ T : Jet Ω →L[ℝ] H Ω, ∀ (φ : Plane → Vec) (h : ContDiff ℝ ∞ φ)
      (k : HasCompactSupport φ), tsupport φ ⊆ Ω → ∀ j : H1 Ω,
      ⟪ofTest Ω φ h.continuous k, T j.val⟫_ℝ =
        ∫ x in Ω, ⟪F x (fderiv ℝ φ x (axis i)), j.val 0 x⟫_ℝ := by
  obtain ⟨A,hA⟩ := multiplier dom hF.continuous
  obtain ⟨B,hB⟩ := multiplier dom
    ((hF.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))
  refine ⟨-((ContinuousLinearMap.adjoint A).comp (coord Ω i.succ) +
    (ContinuousLinearMap.adjoint B).comp (coord Ω 0)), ?_⟩
  intro φ h k hs j
  let ψ := fun x => F x (φ x)
  have hψ : ContDiff ℝ ∞ ψ := hF.clm_apply h
  have ht : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx hz
    exact hx (by simp [ψ, hz])
  have kψ : HasCompactSupport ψ := IsCompact.of_isClosed_subset k (isClosed_tsupport _) ht
  let v := ofTest Ω φ h.continuous k
  let w := dirTest Ω φ h k i
  have hw : ⇑w =ᵐ[volume.restrict Ω] fun x => fderiv ℝ φ x (axis i) := ofTest_ae _ _ _
  have h₁ : ofTest Ω ψ hψ.continuous kψ = A v := by
    apply Lp.ext
    exact (ofTest_ae _ _ _).trans (hA v φ (ofTest_ae _ _ _)).symm
  have h₂ : dirTest Ω ψ hψ kψ i = A w + B v := by
    apply Lp.ext
    have hd : ⇑(dirTest Ω ψ hψ kψ i) =ᵐ[volume.restrict Ω]
        fun x => fderiv ℝ ψ x (axis i) := ofTest_ae _ _ _
    filter_upwards [hd, Lp.coeFn_add (A w) (B v), hA w _ hw, hB v φ (ofTest_ae _ _ _)]
      with x h₁' h₂' h₃' h₄'
    rw [h₁', h₂', Pi.add_apply, h₃', h₄']
    unfold ψ
    rw [fderiv_clm_apply (hF.differentiable (by simp) _) (h.differentiable (by simp) _)]
    rfl
  have hp := j.property ψ hψ kψ (ht.trans hs) i
  rw [h₁, h₂, inner_add_left] at hp
  change ⟪v, -(ContinuousLinearMap.adjoint A (j.val i.succ) +
    ContinuousLinearMap.adjoint B (j.val 0))⟫_ℝ = _
  rw [inner_neg_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  have he : -(⟪A v, j.val i.succ⟫_ℝ + ⟪B v, j.val 0⟫_ℝ) = ⟪A w, j.val 0⟫_ℝ := by
    rw [add_comm ⟪A w, j.val 0⟫_ℝ, ← add_assoc] at hp
    exact neg_eq_of_add_eq_zero_right hp
  rw [he, L2.inner_def]
  apply integral_congr_ae
  exact (hA w _ hw).comp₂ (inner ℝ) (Filter.EventuallyEq.refl _ _)

private theorem mixed (dom : Domain Ω Γ) {F : Fin 2 → Plane → Vec →L[ℝ] Vec}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    ∃ T : Jet Ω →L[ℝ] H Ω, ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ j : H1 Ω,
      forcePair (T j.val) φ =
        ∑ i : Fin 2, ∫ x in Ω, ⟪F i x (fderiv ℝ φ x (axis i)), j.val 0 x⟫_ℝ := by
  choose T hT using fun i => mixed_component dom i (hF i)
  refine ⟨∑ i, T i, ?_⟩
  intro φ h k hs j
  rw [pair_inner _ h.continuous k, sum_apply, inner_sum]
  exact Finset.sum_congr rfl (fun i _ => hT i φ h k hs j)

private theorem viscous (q : Background Ω) (dom : Domain Ω Γ) :
    ∃ L : H Ω, ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → forcePair L φ = viscousPair q.j.val φ := by
  let D (i : Fin 2) (x : Plane) := fderiv ℝ q.V x (axis i)
  have hD (i : Fin 2) : ContDiff ℝ ∞ (D i) :=
    (q.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose j _ hj using fun i => dom.smooth_jet (hD i)
  refine ⟨∑ i : Fin 2, -(j i).val i.succ, ?_⟩
  intro φ h k hs
  rw [pair_inner _ h.continuous k, inner_sum, viscousPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_neg_right, inner_ofTest]
  calc
    _ = -(∫ x in Ω, ⟪fderiv ℝ (D i) x (axis i), φ x⟫_ℝ) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hj i i] with x hx
      rw [hx, real_inner_comm]
    _ = _ := by
      rw [← test_parts h k hs i (hD i)]
      apply integral_congr_ae
      filter_upwards [q.grad i] with x hx
      rw [hx]

/-- The two mixed stresses and the viscous term of a smooth background
are represented by L² forces on every interior momentum test. -/
theorem force (q : Background Ω) (dom : Domain Ω Γ) :
    ∃ (M N : Jet Ω →L[ℝ] H Ω) (L : H Ω), ∀ φ : Plane → Vec,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∀ j : H1 Ω, forcePair (M j.val) φ = stressPair (q.j.val 0) (j.val 0) φ) ∧
      (∀ j : H1 Ω, forcePair (N j.val) φ = stressPair (j.val 0) (q.j.val 0) φ) ∧
      forcePair L φ = viscousPair q.j.val φ := by
  let F (i : Fin 2) (x : Plane) := q.V x i • ContinuousLinearMap.id ℝ Vec
  let G (i : Fin 2) (x : Plane) :=
    (innerSL ℝ (q.V x)).smulRight (EuclideanSpace.single i (1 : ℝ) : Vec)
  have hF (i : Fin 2) : ContDiff ℝ ∞ (F i) :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp q.smooth).smul
      contDiff_const
  have hG (i : Fin 2) : ContDiff ℝ ∞ (G i) :=
    ((innerSL ℝ (E := Vec)).contDiff.comp q.smooth).smulRight contDiff_const
  obtain ⟨M,hM⟩ := mixed dom hF
  obtain ⟨N,hN⟩ := mixed dom hG
  obtain ⟨L,hL⟩ := q.viscous dom
  refine ⟨M,N,L,?_⟩
  intro φ h k hs
  refine ⟨?_,?_,hL φ h k hs⟩
  · intro j
    rw [hM φ h k hs j, stressPair]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [q.value] with x hx
    simp only [F, hx, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left]
    rw [real_inner_comm]
  · intro j
    rw [hN φ h k hs j, stressPair]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [q.value] with x hx
    simp [G, hx, real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]

end LocalizedBoundary.Background
