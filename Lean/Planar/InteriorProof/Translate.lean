module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Symbols
public import Planar.InteriorProof.PropResponse

/-!
# Local generation from pairs of translates

Apply the transform identity to an arbitrary scalar annihilator of
the curl space. Extend the annihilator by zero outside the domain.
This establishes the local limit step of the mixed interaction argument in dual form.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Moments
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {E : Submodule ℝ (X Ω)} {H f g k : Plane → ℝ}

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem part_shift (v z : Plane) (hf : ContDiff ℝ ∞ f) :
    part v (fun x => f (x-z)) = fun x => part v f (x-z) := by
  funext x
  have h := ((hf.differentiable (by simp) (x-z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)).fderiv
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l v) h

theorem lap_shift (z : Plane) (hf : ContDiff ℝ ∞ f) :
    lap (fun x => f (x-z)) = fun x => lap f (x-z) := by
  rw [lap,part_shift _ z hf,part_shift _ z hf,
    part_shift _ z (part_smooth _ hf),part_shift _ z (part_smooth _ hf)]
  rfl

theorem paired_eq (hi : LocallyIntegrable H volume)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hf : ContDiff ℝ ∞ f) (z : Plane) :
    paired H g f z = ∫ x, H x * bracket g (fun t => f (t-z)) x := by
  have aux {a b : Plane → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
      (hb : Continuous b) : Integrable (fun x => (H * a) x * b (x-z)) := by
    have h : Continuous (fun x => b (x-z)) := hb.comp (continuous_id.sub continuous_const)
    have h' : Integrable (fun x => H x * (a x * b (x-z))) :=
      hi.integrable_smul_right_of_hasCompactSupport (ha.mul h) hac.mul_right
    simpa only [Pi.mul_apply,mul_assoc] using h'
  have h₁ := aux (part_smooth e₁ hg).continuous (part_compact _ hc)
    (part_smooth e₂ (lap_smooth hf)).continuous
  have h₂ := aux (part_smooth e₂ hg).continuous (part_compact _ hc)
    (part_smooth e₁ (lap_smooth hf)).continuous
  have h₃ := aux (part_smooth e₂ (lap_smooth hg)).continuous (part_compact _ (lap_compact hc))
    (part_smooth e₁ hf).continuous
  have h₄ := aux (part_smooth e₁ (lap_smooth hg)).continuous (part_compact _ (lap_compact hc))
    (part_smooth e₂ hf).continuous
  simp only [paired,Pi.sub_apply,Pi.add_apply,response]
  rw [← integral_sub' h₁ h₂,← integral_add' (h₁.sub h₂) h₃,
    ← integral_sub' ((h₁.sub h₂).add h₃) h₄]
  apply integral_congr_ae
  filter_upwards with x
  simp only [bracket,lap_shift z hf,part_shift _ z hf,part_shift _ z (lap_smooth hf),Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  ring

theorem generate (hi : LocallyIntegrable H volume)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k)
    (hn : ∀ x, k x ≤ 0) (h₀ : k 0 < 0)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hall : ∀ z, (∫ x, H x * bracket g (fun t => k (t-z)) x) = 0)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, H x * bracket g f x) = 0 := by
  have hz : paired H g k = 0 := funext fun z => (paired_eq hi hg hc hk z).trans (hall z)
  have he := paired_eq hi hg hc hf 0
  simpa only [paired_zero hi hg hc hk ht hn h₀ hz hf hs,Pi.zero_apply,sub_zero] using he.symm

def hasCurl (E : Submodule ℝ (X Ω)) (b : Plane → ℝ) : Prop :=
  ∃ v ∈ E, ⇑(curl Ω v) =ᵐ[volume.restrict Ω] b

theorem kills {ψ : Scalar Ω} (ho : IsOpen Ω) (hy : CurlOrthogonal E ψ)
    {b : Plane → ℝ} (hb : hasCurl E b) : (∫ x, Ω.indicator ⇑ψ x * b x) = 0 := by
  obtain ⟨v,hv,he⟩ := hb
  have h := hy v hv
  rw [L2.inner_def] at h
  simp_rw [← Set.indicator_mul_left Ω (⇑ψ) b]
  rw [integral_indicator ho.measurableSet]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [Real.inner_apply,hx]

theorem hasCurl_of_kills (dom : Domain Ω Γ) (hE : IsClosed (E : Set (X Ω)))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω)
    (hg : ContDiff ℝ ∞ g)
    (h : ∀ ψ : Scalar Ω, CurlOrthogonal E ψ →
      (∫ x, Ω.indicator ⇑ψ x * bracket f g x) = 0) : hasCurl E (bracket f g) := by
  obtain ⟨a,ha,_⟩ := bracket_test dom.isOpen hg hf hc hs
  let v := reconstruction dom.curl_bijective (testLp Ω a)
  have he : ⇑(curl Ω v) =ᵐ[volume.restrict Ω] bracket f g := by
    rw [show curl Ω v = _ from curl_reconstruction dom.curl_bijective _]
    exact (testLp_ae Ω a).trans (Eventually.of_forall ha)
  refine ⟨v,?_,he⟩
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish E hE v).mpr
  intro L hL
  obtain ⟨ψ,hψ⟩ := dual_by_curl dom L
  have hz := h ψ fun w hw => (hψ w).symm.trans (hL w hw)
  simp_rw [← Set.indicator_mul_left Ω (⇑ψ) (bracket f g)] at hz
  rw [integral_indicator dom.isOpen.measurableSet] at hz
  rw [hψ,L2.inner_def]
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [Real.inner_apply,hx]

end Planar.Interior.Shifts
