module
public import Boundary.WeakResidual
public import Boundary.GalerkinCompact

/-!
# Passing the advective term to the limit

For a fixed component and a fixed spatial test, multiplication by the
test field defines a bounded operator on vector L². The time weight
gives a second bounded operator. The tested quadratic integral is their
pairing with the velocity in the space-time Hilbert space.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Free
open Set MeasureTheory Spatial Filter
open scoped Topology InnerProductSpace
variable {Ω : Set Plane} {μ : Measure ℝ} {φ : Plane → Vec} {χ : ℝ → ℝ}

theorem test_operator (Ω : Set Plane) (i : Fin 2) (hφ : Continuous φ)
    (hk : HasCompactSupport φ) : ∃ M : H Ω →L[ℝ] H Ω, ∀ U : H Ω,
      ⇑(M U) =ᵐ[volume.restrict Ω] fun x => U x i • φ x := by
  obtain ⟨M,hM,h⟩ := multiplier Ω i hφ hk
  refine ⟨{toFun := M, map_add' := ?_, map_smul' := ?_, cont := hM},h⟩
  · intro u v
    apply Lp.ext
    filter_upwards [h (u+v), Lp.coeFn_add u v, Lp.coeFn_add (M u) (M v), h u, h v]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,PiLp.add_apply,add_smul]
  · intro a u
    apply Lp.ext
    filter_upwards [h (a • u), Lp.coeFn_smul a u, Lp.coeFn_smul a (M u),h u]
      with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,PiLp.smul_apply,smul_smul]
    rfl

theorem time_weight (Ω : Set Plane) (μ : Measure ℝ) (hc : Continuous χ)
    (hk : HasCompactSupport χ) : ∃ T : Lp (H Ω) 2 μ → Lp (H Ω) 2 μ,
      Continuous T ∧ ∀ U : Lp (H Ω) 2 μ, ⇑(T U) =ᵐ[μ] fun t => χ t • U t := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  have hpos : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have ht (t : ℝ) (x : H Ω) : ‖χ t • x‖ ≤ C * ‖x‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
  have hm (U : Lp (H Ω) 2 μ) : MemLp (fun t => χ t • U t) 2 μ :=
    (Lp.memLp U).of_le_mul (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable U))
      (Eventually.of_forall fun t => ht t (U t))
  let T (u : Lp (H Ω) 2 μ) := (hm u).toLp _
  refine ⟨T,?_,fun u => (hm u).coeFn_toLp⟩
  suffices LipschitzWith ⟨C,hpos⟩ T from this.continuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro u v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (T u) (T v), Lp.coeFn_sub u v, (hm u).coeFn_toLp,
    (hm v).coeFn_toLp] with t h₁ h₂ h₃ h₄
  simp only [T] at h₁ ⊢
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,← smul_sub]
  exact ht t _

def advective (i : Fin 2) (φ : Plane → Vec) (χ : ℝ → ℝ)
    (u : Lp (H Ω) 2 μ) (t : ℝ) := χ t * ∫ x in Ω, u t x i * ⟪u t x, φ x⟫_ℝ

theorem advective_continuous (Ω : Set Plane) (μ : Measure ℝ) (i : Fin 2)
    (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (hc : Continuous χ) (hχ : HasCompactSupport χ) :
    (∀ u : Lp (H Ω) 2 μ, Integrable (advective i φ χ u) μ) ∧
      Continuous (fun u : Lp (H Ω) 2 μ => ∫ t, advective i φ χ u t ∂μ) := by
  obtain ⟨M,hM⟩ := test_operator Ω i hφ hk
  obtain ⟨T,hT,h⟩ := time_weight Ω μ hc hχ
  let A := M.compLpL 2 μ
  have he (u : Lp (H Ω) 2 μ) :
      advective i φ χ u =ᵐ[μ] fun t => ⟪T u t, A u t⟫_ℝ := by
    filter_upwards [h u, M.coeFn_compLpL u] with t hu hv
    unfold advective A
    rw [hu,hv,real_inner_smul_left,L2.inner_def]
    apply congrArg (χ t * ·)
    apply integral_congr_ae
    filter_upwards [hM (u t)] with x hx
    rw [hx,real_inner_smul_right]
  refine ⟨fun u => (L2.integrable_inner (𝕜 := ℝ) (T u) (A u)).congr (he u).symm, ?_⟩
  have eq (u : Lp (H Ω) 2 μ) : (∫ t, advective i φ χ u t ∂μ) = ⟪T u, A u⟫_ℝ :=
    (integral_congr_ae (he u)).trans (L2.inner_def _ _).symm
  simp only [eq]
  exact hT.inner A.continuous

end LocalizedBoundary.Free

namespace LocalizedBoundary
open Set MeasureTheory Spatial Filter Free
open scoped Topology
variable {Ω Γ : Set Plane} {μ : Measure ℝ}

set_option maxHeartbeats 1200000 in
/-- One subsequence for all the smooth test fields in the quadratic
term of the momentum equation, with no diagonal extraction over tests. -/
theorem Domain.galerkin_nonlinear (h : Domain Ω Γ) (m : DirichletModes Ω)
    (u : ℕ → Lp (X Ω) 2 μ) {M : ℝ}
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M)
    (hc : ∀ i, IsCompact (closure (range (fun n => m.timeCoefficient i (u n))))) :
    ∃ (σ : ℕ → ℕ) (v : Lp (H Ω) 2 μ), StrictMono σ ∧
      Tendsto (fun n => (val Ω).compLpL 2 μ (u (σ n))) atTop (𝓝 v) ∧
      ∀ (φ : Plane → Vec) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Continuous χ → HasCompactSupport χ → ∀ i : Fin 2,
        let q := fun x => fderiv ℝ φ x (axis i)
        Tendsto (fun n => ∫ t, advective i q χ ((val Ω).compLpL 2 μ (u (σ n))) t ∂μ)
          atTop (𝓝 (∫ t, advective i q χ v t ∂μ)) := by
  obtain ⟨σ,v,hσ,hv⟩ := h.galerkin_compact m u hb hc
  refine ⟨σ,v,hσ,hv,?_⟩
  intro φ χ hφ hk ht hχ i q
  have hq := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))
  have he := (advective_continuous Ω μ i (φ := q) hq (hk.fderiv_apply ℝ (axis i)) ht hχ).2
  exact (he.tendsto v).comp hv

end LocalizedBoundary
