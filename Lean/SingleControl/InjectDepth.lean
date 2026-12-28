module
public import SingleControl.InjectScaled
public import Boundary.WallDepth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A normalized defining function and a boundary layer integral -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 310000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d : Plane → ℝ} {r : ℝ}

structure Depth (Ω : Set Plane) (d : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ d
  compact : HasCompactSupport d
  interior : ∀ x ∈ Ω, d x < 0
  zero : ∀ x ∈ frontier Ω, d x = 0
  normal : ∀ x ∈ frontier Ω, ‖gradient d x‖ = 1

theorem depth_exists (dom : Domain Ω Γ) : ∃ d, Depth Ω d := by
  obtain ⟨d,hs,hk,hi,hf⟩ := dom.wall_function
  refine ⟨d,hs,hk,fun x hx => (hi _).mp hx,fun x hx => (hf x hx).1,?_⟩
  intro x hx
  obtain ⟨g,hg,h₀,hn,he⟩ := dom.smooth x hx
  rw [(hf x hx).2,WallDepth.wallNormal_eq dom hx hg h₀ hn he,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem Depth.near (h : Depth Ω d) (dom : Domain Ω Γ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ Ω, |d x| ≤ r → 1/2 ≤ ‖gradient d x‖ := by
  let E := closure Ω ∩ {x | ‖gradient d x‖ ≤ 1/2}
  have hk : IsCompact E := dom.bounded.isCompact_closure.inter_right
    (isClosed_le (continuous_gradient h.smooth).norm continuous_const)
  by_cases hn : E.Nonempty
  · obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn hn h.smooth.continuous.abs.continuousOn
    have hi : x ∈ Ω := by
      by_contra hz
      have hs : x ∈ frontier Ω := ⟨hx.1,fun hv => hz (interior_subset hv)⟩
      have he : ‖gradient d x‖ ≤ 1/2 := hx.2
      rw [h.normal x hs] at he
      norm_num at he
    have h₀ := abs_pos.mpr (h.interior x hi).ne
    filter_upwards [Ioo_mem_nhdsGT h₀] with r hr
    intro y hy hd
    exact le_of_not_ge fun he => (hr.2.not_ge ((hm ⟨subset_closure hy,he⟩).trans hd))
  · exact Eventually.of_forall fun r y hy _ =>
      le_of_not_ge fun he => hn ⟨y,subset_closure hy,he⟩

theorem divergence_smooth {v : Plane → Vec} (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (divergence v) := by
  unfold divergence
  apply ContDiff.sum
  intro i _
  have hg : ContDiff ℝ ∞ (fderiv ℝ v) := h.fderiv_right (by simp)
  exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp
    (hg.clm_apply (contDiff_const (c := axis i)))

theorem divergence_compact {v : Plane → Vec} (h : HasCompactSupport v) :
    HasCompactSupport (divergence v) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport v) h
  intro x hx
  by_contra hn
  apply hx
  unfold divergence
  apply Finset.sum_eq_zero
  intro i _
  have he : fderiv ℝ v x (axis i) = 0 := image_eq_zero_of_notMem_tsupport
    (f := fun y => fderiv ℝ v y (axis i))
    (fun hy => hn (tsupport_fderiv_apply_subset ℝ (axis i) hy))
  rw [he]
  rfl

def transition (r t : ℝ) := r*Real.arctan (t/r)

theorem transition_deriv (hr : 0 < r) (t : ℝ) :
    HasDerivAt (transition r) (1/(1+(t/r)^2)) t := by
  have he := ((Real.hasDerivAt_arctan (t/r)).comp t ((hasDerivAt_id' t).div_const r)).const_mul r
  exact he.congr_deriv (by field_simp)

theorem chain_gradient (hd : ContDiff ℝ ∞ d)
    {g : ℝ → ℝ} {c : ℝ} {x : Plane} (hg : HasDerivAt g c (d x)) :
    gradient (g ∘ d) x = c • gradient d x := by
  change gradMap (fderiv ℝ (g ∘ d) x) = c • gradMap (fderiv ℝ d x)
  rw [(hg.comp_hasFDerivAt x (hd.differentiable (by simp) x).hasFDerivAt).fderiv,map_smul]

end SingleControl.Injection
