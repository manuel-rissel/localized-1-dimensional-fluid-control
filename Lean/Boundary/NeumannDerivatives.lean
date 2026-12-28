module

public import Boundary.NeumannChart

/-!
# Differentiating the potential up to the wall

Use positive heights throughout the differentiation. At a separating
wall label, all horizontal derivative densities are nonnegative. They
increase as the height tends to zero. Continuity of the pulled-back
gradient controls their integrals and gives integrability of the
limiting kernel, including at gate endpoints.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H ψ : Plane → ℝ}
  {F : Plane → Plane} {s : ℝ → ℝ}

omit spatialPair in
/-- A finite limit for the masses of an increasing sequence of
nonnegative densities determines the mass of its pointwise limit. -/
lemma finite_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {m : ℝ}
    (hi : ∀ n, Integrable (f n)) (h₀ : ∀ n y, 0 ≤ f n y)
    (hmono : ∀ y, Monotone (fun n => f n y))
    (hp : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hm : Tendsto (fun n => ∫ y, f n y) atTop (𝓝 m)) :
    Integrable g ∧ m = ∫ y, g y := by
  have he (n : ℕ) : ENNReal.ofReal (∫ y, f n y) = ∫⁻ y, ‖f n y‖ₑ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (h₀ n _)] using
      ofReal_integral_norm_eq_lintegral_enorm (hi n)
  have hlim := (ENNReal.tendsto_ofReal hm).congr' (Eventually.of_forall he)
  have hg : Integrable g := integrable_of_tendsto (Eventually.of_forall hp)
    (fun n => (hi n).aestronglyMeasurable) (by rw [hlim.liminf_eq]; exact ENNReal.ofReal_ne_top)
  exact ⟨hg, tendsto_nhds_unique hm (integral_tendsto_of_tendsto_of_monotone hi hg
    (Eventually.of_forall hmono) (Eventually.of_forall hp))⟩

theorem Representation.derivative (h : Representation c H F s)
    (hH : ∀ x ∈ closure Ω, DifferentiableAt ℝ H x)
    (a b : ℝ) (hb : 0 < b) (u v : ℝ) :
    Integrable (slope s a b u v) ∧ Real.pi * fderiv ℝ (H ∘ F) (a,b) (u,v) =
      ∫ y, slope s a b u v y := by
  have hx := subset_closure (h.domain.mapsTo (show (a,b) ∈ upper from hb))
  have hd := ((hH _ hx).comp (a,b) (h.smooth.differentiable (by simp) _)).hasFDerivAt
  have hL : HasDerivAt (fun t : ℝ => (a+t*u,b+t*v)) (u,v) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add a).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add b)
  have h₁ := (hd.comp_hasDerivAt_of_eq 0 hL (by simp)).const_mul Real.pi
  obtain ⟨hi,h₂⟩ := integral_deriv h.labels hb (h.integrable a b hb) u v
  obtain ⟨C,hC⟩ := h.potential
  refine ⟨hi,h₁.unique ((h₂.const_add C).congr_of_eventuallyEq ?_)⟩
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < b+t*v :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hb))
  exact he.mono (fun t ht => hC _ _ ht)

/-- Recover both Cartesian derivatives in a chart centered at i. -/
theorem Representation.at_i (h : Representation c H F s)
    (hH : ∀ x ∈ closure Ω, DifferentiableAt ℝ H x) :
    Integrable (density s) ∧ Integrable (fun y => s y * density s y) ∧
    Real.pi * fderiv ℝ (H ∘ F) (0,1) (1,0) = ∫ y, s y * density s y ∧
    Real.pi * fderiv ℝ (H ∘ F) (0,1) (0,1) = -(∫ y, density s y) := by
  obtain ⟨h₁,e₁⟩ := h.derivative hH 0 1 one_pos 1 0
  obtain ⟨h₂,e₂⟩ := h.derivative hH 0 1 one_pos 0 1
  have a : slope s 0 1 1 0 = fun y => s y * density s y := by
    ext y
    unfold slope density
    ring
  have b : slope s 0 1 0 1 = fun y => -density s y := by
    ext y
    unfold slope density
    ring
  rw [a] at h₁ e₁
  rw [b] at h₂ e₂
  rw [integral_neg] at e₂
  exact ⟨by simpa using h₂.neg,h₁,e₁,e₂⟩

lemma slope_limit (s : ℝ → ℝ) (y : ℝ) :
    Tendsto (fun b => slope s 0 b 1 0 y) (𝓝 0) (𝓝 (flux y / s y)) := by
  by_cases hz : s y = 0
  · simp [slope,hz]
  have ht : ContinuousAt (fun b => slope s 0 b 1 0 y) 0 := by
    unfold slope
    exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by simp [hz]))
  have eq : slope s 0 0 1 0 y = flux y / s y := by
    simp only [slope,sub_zero,mul_one,mul_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero]
    field_simp
  rw [← eq]
  exact ht

theorem Representation.at_zero (h : Representation c H F s)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hgrad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (hx : F (0,0) ∈ closure Ω) (ho : Ordered s 0) :
    Integrable (fun y => flux y / s y) ∧
    Real.pi * fderiv ℝ (H ∘ F) (0,0) (1,0) = ∫ y, flux y / s y := by
  let b (n : ℕ) := 1/((n:ℝ)+1)
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hline (n : ℕ) := h.derivative (fun x hx => (hgrad x hx).differentiableAt) 0 (b n) (hb n) 1 0
  let f (n : ℕ) := slope s 0 (b n) 1 0
  have hb₀ : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine finite_limit (f := f) (fun n => (hline n).1) ?_ ?_
    (fun y => (slope_limit s y).comp hb₀) ?_
  · intro n y
    simp only [f,slope,mul_one,mul_zero,sub_zero,← mul_div_assoc]
    apply div_nonneg _ (by positivity)
    simpa using flux_sign ho y
  · intro y n m hnm
    exact slope_mono ⟨hb m,one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hnm) 1)⟩ ho y
  let Z := Extension.field ψ
  let L (p : Plane) := Real.pi * Transit.dot (Z (F p)) (fderiv ℝ F p (1,0))
  have hZ : Continuous Z := (Extension.field_smooth hψ).continuous
  have hD := h.smooth.continuous_fderiv (by simp)
  have hc : Continuous L := by
    have hf := h.smooth.continuous
    unfold L Transit.dot
    fun_prop
  have he (p : Plane) (hp : F p ∈ closure Ω) :
      Real.pi * fderiv ℝ (H ∘ F) p (1,0) = L p := by
    rw [fderiv_comp _ (hgrad _ hp).differentiableAt (h.smooth.differentiable (by simp) _),
      (hgrad _ hp).fderiv]
    rfl
  rw [he _ hx]
  refine (hc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hb₀)).congr' ?_
  exact Eventually.of_forall fun n =>
    (he (0,b n) (subset_closure (h.domain.mapsTo (hb n)))).symm.trans (hline n).2

end LocalizedBoundary.HalfPlane
