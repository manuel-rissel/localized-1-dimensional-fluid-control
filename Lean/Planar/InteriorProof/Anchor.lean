module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Local
public import Planar.InteriorProof.Admissible

/-!
# Elimination of the fixed vortex in the translation argument

The difference of two separated, translated steady seeds is steady.
Applying (4.8) to two such differences leaves precisely the mixed
term of the two moving streams.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Moments
open scoped Topology ContDiff
variable {f g k : Plane → ℝ} {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {E : Submodule ℝ (X Ω)} {R : Returns.Rule (X Ω)}

theorem sub_part (v : Plane) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    part v (f-g) = part v f - part v g := by
  funext x
  simp only [part,Pi.sub_apply,fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),sub_apply]

theorem sub_lap (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f-g) = lap f - lap g := by
  unfold lap
  rw [sub_part _ hf hg,sub_part _ hf hg,
    sub_part _ (part_smooth _ hf) (part_smooth _ hg),
    sub_part _ (part_smooth _ hf) (part_smooth _ hg)]
  abel

theorem steady_move {u : Plane} (hf : ContDiff ℝ ∞ f) (hs : selfCurl f = 0) :
    selfCurl (move f u) = 0 := by
  ext x
  have he : selfCurl f (x-u) = 0 := congrFun hs _
  rw [selfCurl_eq] at he
  unfold move
  simp only [selfCurl_eq,lap_shift _ hf,part_shift _ _ hf,
    part_shift _ _ (lap_smooth hf),Pi.zero_apply]
  exact he

theorem steady_diff (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k)
    (hs : selfCurl f = 0) (ht : selfCurl k = 0)
    (hd : Disjoint (tsupport f) (tsupport k)) : selfCurl (f-k) = 0 := by
  funext x
  have a : selfCurl f x = 0 := congrFun hs x
  have b : selfCurl k x = 0 := congrFun ht x
  have c : bracket f k x = 0 := congrFun (bracket_disjoint hd) x
  rw [selfCurl_eq] at a b
  simp only [selfCurl_eq,sub_lap hf hk,sub_part _ hf hk,
    sub_part _ (lap_smooth hf) (lap_smooth hk),Pi.sub_apply,Pi.zero_apply]
  unfold bracket at c
  linear_combination a + b - c

theorem mixed_diff (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (ht : selfCurl k = 0) (hd : Disjoint (tsupport f) (tsupport k))
    (he : Disjoint (tsupport g) (tsupport k)) :
    bracket (f-k) (g-k) = bracket f g := by
  funext x
  have a : selfCurl k x = 0 := congrFun ht x
  have b : bracket f k x = 0 := congrFun (bracket_disjoint hd) x
  have c : bracket g k x = 0 := congrFun (bracket_disjoint he) x
  rw [selfCurl_eq] at a
  unfold bracket at b c ⊢
  simp only [sub_lap hf hk,sub_lap hg hk,sub_part _ hf hk,sub_part _ hg hk,
    sub_part _ (lap_smooth hf) (lap_smooth hk),
    sub_part _ (lap_smooth hg) (lap_smooth hk),Pi.sub_apply]
  linear_combination 2*a - b - c

open Tests

theorem advection_on {u v : tests dom Ω} (hu : EqOn (field u) (Extension.field f) Ω)
    (hv : EqOn (ζ v) (lap g) Ω) :
    ⇑(curl Ω (B u v)) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ (lap g) x (Extension.field f x) := by
  rw [curl_B]
  refine (scalarB_ae u v).trans ?_
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  have he : ζ v =ᶠ[𝓝 x] lap g := by
    filter_upwards [dom.isOpen.mem_nhds hx] with y hy using hv hy
  rw [Tests.advect,he.fderiv_eq,hu hx]

theorem steady_interaction (hE : IsClosed (E : Set (X Ω))) (hR : Returns.Stable R E)
    (hpath : Paths dom Ω R) {u v : tests dom Ω} (hu : u.val ∈ E) (hv : v.val ∈ E)
    (hu₁ : EqOn (field u) (Extension.field f) Ω) (hu₂ : EqOn (ζ u) (lap f) Ω)
    (hv₁ : EqOn (field v) (Extension.field g) Ω) (hv₂ : EqOn (ζ v) (lap g) Ω)
    (hs : selfCurl f = 0) : hasCurl E (bracket f g) := by
  have h : B u u = 0 := by
    apply dom.curl_bijective.1
    rw [map_zero]
    apply Lp.ext
    have h' : ⇑(curl Ω (B u u)) =ᵐ[volume.restrict Ω] selfCurl f := advection_on hu₁ hu₂
    rw [hs] at h'
    exact h'.trans (Lp.coeFn_zero _ _ _).symm
  obtain ⟨a⟩ := hpath u
  have hm : B u u ∈ E := by rw [h]; exact E.zero_mem
  refine ⟨B u v + B v u,a.interaction Subset.rfl hE hR hu hm v hv,?_⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (curl Ω (B u v)) (curl Ω (B v u)),advection_on hu₁ hv₂,
    advection_on hv₁ hu₂] with x he h₁ h₂
  rw [he,Pi.add_apply,h₁,h₂,FlowAnalysis.PhysicalStress.clm_apply_coordinates,
    FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ (lap f) x)]
  simp only [bracket,part,Extension.field,smul_eq_mul]
  ring

end Planar.Interior.Shifts
