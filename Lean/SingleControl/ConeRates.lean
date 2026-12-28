module
public import SingleControl.ConeInlet

/-! # Families of effective traces with inlet multipliers -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology SingleControl.Pulse
open Planar.ArcControl LocalizedBoundary.Spatial
open scoped ENNReal
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] {J : Set ℝ}

/-- Joint continuity and compact support turn a family of representatives
into a continuous family in the space of square-integrable classes. -/
theorem Time.of_joint {X : Type*} [NormedAddCommGroup X]
    (ν : Measure ℝ) [IsFiniteMeasureOnCompacts ν] {f : K × ℝ → X}
    (hf : Continuous f) (hJ : IsCompact J)
    (hs : ∀ p t, t ∉ J → f (p,t) = 0) :
    ∃ V : K → Lp X 2 ν, Continuous V ∧
      (∀ p, ⇑(V p) =ᵐ[ν] fun t => f (p,t)) ∧
      ∀ p, (∀ t, f (p,t) = 0) → V p = 0 := by
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let F : C(K × J,X) :=
    ⟨fun z => f (z.1,z.2.val), hf.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have hm (p : K) : MemLp (fun t => f (p,t)) 2 ν := by
    apply (hf.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact hJ fun t ht =>
      by_contra fun h => ht (hs p t h)
  let V (p : K) := (hm p).toLp _
  have hv (p : K) : ⇑(V p) =ᵐ[ν] fun t => f (p,t) := (hm p).coeFn_toLp
  refine ⟨V,?_,hv,?_⟩
  · let Z := indicatorConstLp 2 hJ.measurableSet hJ.measure_ne_top (1:ℝ) (μ := ν)
    have hz : ⇑Z =ᵐ[ν] J.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp (F.curry.continuous.tendsto p)
    have ht' : Tendsto (fun q => ‖F.curry q - F.curry p‖ * ‖Z‖) (𝓝 p) (𝓝 0) := by
      simpa using ht.mul_const ‖Z‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) ht'
    let d := ‖F.curry q - F.curry p‖
    have hd : 0 ≤ d := norm_nonneg _
    have he : d * ‖Z‖ = ‖d • Z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    rw [he]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (V q) (V p),hv q,hv p,hz,Lp.coeFn_smul d Z]
      with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,Pi.sub_apply,h₂,h₃,h₅,Pi.smul_apply,h₄]
    by_cases h : t ∈ J
    · rw [indicator_of_mem h,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_nonneg hd]
      exact ContinuousMap.norm_coe_le_norm (F.curry q - F.curry p) ⟨t,h⟩
    · simp [hs q t h,hs p t h,h]
  · intro p hp
    apply Lp.ext
    filter_upwards [hv p,Lp.coeFn_zero X 2 ν] with t h₁ h₂
    exact h₁.trans ((hp t).trans h₂.symm)

namespace Inlet
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
  {φ : ℝ → ℝ} (hφ : SingleControl.Inlet.Trace c φ)
  (ν : Measure ℝ) [IsFiniteMeasureOnCompacts ν]

/-- The multiplier only needs to be measurable in the inlet height.
The resulting trace must depend continuously on the parameters, time
and arclength, and vanish off a common compact time set. -/
theorem effective {C : K → ℝ → ℝ → ℝ}
    (hm : ∀ k t, Measurable (C k t)) (hp : ∀ k t r, 0 ≤ C k t r)
    (hc : Continuous (fun z : (K × ℝ) × ℝ => φ z.2 * C z.1.1 z.1.2 (p.u z.2)))
    (hJ : IsCompact J) (hs : ∀ k t, t ∉ J → ∀ y, φ y * C k t (p.u y) = 0)
    (hφ : SingleControl.Inlet.Trace c φ) :
    ∃ D : K → Lp (Lp ℝ 2 (ds c)) 2 ν, Continuous D ∧
      (∀ k, ∀ᵐ t ∂ν, D k t ∈ (directions p φ).carrier) ∧
      (∀ k, ∀ᵐ t ∂ν, ⇑(D k t) =ᵐ[ds c] fun y => φ y * C k t (p.u y)) ∧
      ∀ k, ∀ᵐ t ∂ν, t ∉ J → D k t = 0 := by
  have hz (z : K × ℝ) (y) (hy : y ∉ Icc 0 c.L) :
      φ y * C z.1 z.2 (p.u y) = 0 := by
    rw [hφ.off y (fun h => hy (Ioo_subset_Icc_self h)),zero_mul]
  obtain ⟨V,hV,he,hv⟩ := Time.of_joint (ds c) hc isCompact_Icc hz
  have hv' (k t) (ht : t ∉ J) : V (k,t) = 0 := hv _ (hs k t ht)
  obtain ⟨D,hD,hvD,_⟩ := Time.of_joint ν hV hJ hv'
  refine ⟨D,hD,?_,?_,?_⟩
  · intro k
    filter_upwards [hvD k] with t ht
    rw [ht]
    exact (mem p hφ _).mpr ⟨C k t,hm k t,hp k t,he _⟩
  · intro k
    filter_upwards [hvD k] with t ht
    rw [ht]
    exact he _
  · intro k
    filter_upwards [hvD k] with t ht using fun h => ht.trans (hv' k t h)

/-- A nonpositive background has a compensating correction in the
cone that cancels its entire vorticity trace. -/
theorem cancellation {a : K → ℝ → ℝ} (ha : Continuous (fun z : K × ℝ => a z.1 z.2))
    (hneg : ∀ k t, a k t ≤ 0) (hJ : IsCompact J) (hs : ∀ k, tsupport (a k) ⊆ J)
    (hφ : SingleControl.Inlet.Trace c φ) :
    ∃ D : K → Lp (Lp ℝ 2 (ds c)) 2 ν, Continuous D ∧
      (∀ k, ∀ᵐ t ∂ν, D k t ∈ (directions p φ).carrier) ∧
      (∀ k, ∀ᵐ t ∂ν, ∀ᵐ y ∂ds c, a k t * φ y + D k t y = 0) ∧
      ∀ k, ∀ᵐ t ∂ν, t ∉ J → D k t = 0 := by
  let C := fun k t (_ : ℝ) => -a k t
  have hf (k t) (ht : t ∉ J) (y : ℝ) : φ y * C k t (p.u y) = 0 := by
    have h : a k t = 0 := by_contra fun h => ht (hs k (subset_tsupport _ h))
    simp [C,h]
  obtain ⟨D,hD,hd,he,hj⟩ := effective p ν (C := C) (fun _ _ => measurable_const)
    (fun k t _ => neg_nonneg.mpr (hneg k t))
    ((hφ.smooth.continuous.comp continuous_snd).mul (ha.comp continuous_fst).neg)
    hJ hf hφ
  refine ⟨D,hD,hd,?_,hj⟩
  intro k
  filter_upwards [he k] with t ht
  filter_upwards [ht] with y hy
  rw [hy]
  unfold C
  ring

end Inlet
end SingleControl.Cone
