module
public import SingleControl.ResetSpectrum

/-! # Uniform estimates in the reset lemma

Integrate the interpolation inequality over the mesh intervals. The
comparison constant is allowed to depend on the interval and the datum.
Derivatives across averaging times are never used.
-/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω : Set Plane} {e : Scalar Ω} {b : ℝ}
local notation "τ" => volume.restrict (Ioo (0:ℝ) b)

/-- Squared interpolation with a freely prescribed energy coefficient. -/
theorem square_estimate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℝ} (he : ∀ᵐ x ∂volume.restrict Ω, e x = a) (hne : e ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z G, DirichletGraph (Ω := Ω) z G →
      ∀ c : ℝ, ∀ ψ V, WeakPoisson (z - c • e) ψ V →
        ‖z‖^2 ≤ ε * ‖G‖^2 + C * ‖V‖^2 := by
  let δ := Real.sqrt (ε / 2)
  have hd : 0 < δ := Real.sqrt_pos.mpr (half_pos hε)
  obtain ⟨K,hK,hg⟩ := interpolation ho hb he hne hd
  refine ⟨2*K^2,by positivity,?_⟩
  intro z G h c ψ V hv
  have hd' : 2 * δ^2 = ε := by unfold δ; rw [Real.sq_sqrt (half_pos hε).le]; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) (hg z G h c ψ V hv) 2).trans ?_
  rw [← hd']
  nlinarith only [sq_nonneg (δ*‖G‖ - K*‖V‖)]

/-- V is the Dirichlet Poisson gradient for the deviation from the
current spatial constant. Only its integrated squared norm is needed. -/
structure Comparison (e : Scalar Ω) (T : ℝ)
    (z : ℝ → Scalar Ω) (G V : ℝ → H Ω) : Prop where
  value : Integrable (fun t => ‖z t‖ ^ 2) (volume.restrict (Ioo (0:ℝ) T))
  energy : Integrable (fun t => ‖G t‖ ^ 2) (volume.restrict (Ioo (0:ℝ) T))
  deviation : Integrable (fun t => ‖V t‖ ^ 2) (volume.restrict (Ioo (0:ℝ) T))
  graph : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), DirichletGraph (z t) (G t)
  negative : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), ∃ c : ℝ, ∃ ψ, WeakPoisson (z t - c • e) ψ (V t)

/-- The tolerance is chosen before the datum and the mesh. -/
theorem small_time_mean (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℝ} (he : ∀ᵐ x ∂volume.restrict Ω, e x = a) (hne : e ≠ 0)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : ℝ → Scalar Ω) (G V : ℝ → H Ω),
      Comparison e b z G V → (∫ t, ‖G t‖ ^ 2 ∂τ) ≤ M →
      (∫ t, ‖V t‖ ^ 2 ∂τ) < δ → (∫ t, ‖z t‖ ^ 2 ∂τ) < ε := by
  let η := ε / 2 / (M+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,h⟩ := square_estimate ho hb he hne hη
  refine ⟨ε/2/C,by positivity,?_⟩
  intro z G V hz hg hv
  have hi := integral_mono_ae hz.value
    ((hz.energy.const_mul η).add (hz.deviation.const_mul C)) (by
      filter_upwards [hz.graph,hz.negative] with t ht hp
      obtain ⟨c,ψ,hp⟩ := hp
      exact h _ _ ht c ψ _ hp)
  rw [integral_add' (hz.energy.const_mul η) (hz.deviation.const_mul C),
    integral_const_mul,integral_const_mul] at hi
  have hg' : η * (∫ t, ‖G t‖ ^ 2 ∂τ) ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_right zero_le_one)) hη.le).trans
    exact (div_mul_cancel₀ _ (by positivity : M + 1 ≠ 0)).le
  exact hi.trans_lt (by linarith only [hg',(lt_div_iff₀ hC).mp hv])

end SingleControl.Reset
