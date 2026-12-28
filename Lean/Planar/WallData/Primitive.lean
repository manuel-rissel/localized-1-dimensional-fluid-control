module

public import Planar.WallData.Fields
public import Boundary.PotentialExtension
public import Boundary.RiemannMap
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # A primitive of a closed form on the closed fluid region -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Metric
local notation "𝔹" => ball (0:ℂ) 1
variable {D : Plane → Plane →L[ℝ] ℝ}

theorem flatten (dom : Domain Ω Γ) :
    ∃ (F : Plane → ℂ) (G : ℂ → Plane), MapsTo F Ω 𝔹 ∧ MapsTo G 𝔹 Ω ∧
      LeftInvOn G F Ω ∧ DifferentiableOn ℝ F Ω ∧ ContDiffOn ℝ 2 G 𝔹 := by
  obtain ⟨x,hx⟩ := dom.nonempty
  obtain ⟨f,g,hf,hg,hF,hG,hi,_⟩ := dom.riemann_map hx
  let e := Complex.equivRealProdCLM
  have h₁ : MapsTo e.symm Ω (e.symm '' Ω) := mapsTo_image _ _
  have h₂ : MapsTo e (e.symm '' Ω) Ω := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨f ∘ e.symm,e ∘ g,hF.mapsTo.comp h₁,h₂.comp hG.mapsTo,?_,
    (hf.restrictScalars ℝ).comp e.symm.differentiable.differentiableOn h₁,?_⟩
  · intro y hy
    simp only [Function.comp_apply,hi.1 (h₁ hy),ContinuousLinearEquiv.apply_symm_apply]
  · exact e.contDiff.comp_contDiffOn ((hg.contDiffOn isOpen_ball).restrict_scalars ℝ)

/-- A closed one-form on the fluid pulls back to a closed one-form on
the disk. The second derivatives of the change of variables cancel by
symmetry. -/
theorem pullback {G : ℂ → Plane} (hG : ContDiffOn ℝ 2 G 𝔹)
    (hm : MapsTo G 𝔹 Ω) (hc : ContDiff ℝ 1 D)
    (hs : ∀ a ∈ Ω, ∀ x y, fderiv ℝ D a x y = fderiv ℝ D a y x) :
    ∃ f : ℂ → ℝ, ∀ z ∈ 𝔹, HasFDerivAt f ((D (G z)).comp (fderiv ℝ G z)) z := by
  let W (z : ℂ) := (D (G z)).comp (fderiv ℝ G z)
  have hg (z : ℂ) (hz : z ∈ 𝔹) := hG.contDiffAt (isOpen_ball.mem_nhds hz)
  have hd (z : ℂ) (hz : z ∈ 𝔹) :=
    (((hc.differentiable one_ne_zero (G z)).hasFDerivAt.comp z
      ((hg z hz).differentiableAt (by norm_num)).hasFDerivAt).clm_comp
        (((hg z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  apply (convex_ball (0:ℂ) 1).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (show DifferentiableOn ℝ W 𝔹 from fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
  intro z hz u v
  have he : fderiv ℝ W z = _ := (hd z hz).fderiv
  rw [he]
  change D (G z) (fderiv ℝ (fderiv ℝ G) z u v) +
      fderiv ℝ D (G z) (fderiv ℝ G z u) (fderiv ℝ G z v) =
    D (G z) (fderiv ℝ (fderiv ℝ G) z v u) +
      fderiv ℝ D (G z) (fderiv ℝ G z v) (fderiv ℝ G z u)
  rw [(hg z hz).isSymmSndFDerivAt (by simp) u v,hs _ (hm hz)]

theorem primitive (dom : Domain Ω Γ) (hc : ContDiff ℝ 1 D)
    (hs : ∀ a ∈ Ω, ∀ x y, fderiv ℝ D a x y = fderiv ℝ D a y x) :
    ∃ H : Plane → ℝ, ContDiff ℝ 1 H ∧ ∀ x ∈ closure Ω, HasFDerivAt H (D x) x := by
  obtain ⟨F,G,hF,hG,hi,hf,hg⟩ := flatten dom
  obtain ⟨p,hp⟩ := pullback hg hG hc hs
  have hd (x : Plane) (hx : x ∈ Ω) : HasFDerivAt (p ∘ F) (D x) x := by
    have h₀ := (hf.differentiableAt (dom.isOpen.mem_nhds hx)).hasFDerivAt
    have h₁ := ((hg.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hF hx))).hasFDerivAt
    have he : G ∘ F =ᶠ[𝓝 x] id := (dom.isOpen.eventually_mem hx).mono fun _ ha => hi ha
    have hid : (fderiv ℝ G (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ Plane :=
      ((h₁.comp x h₀).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id _)
    refine ((hp _ (hF hx)).comp x h₀).congr_fderiv ?_
    rw [ContinuousLinearMap.comp_assoc,hid,ContinuousLinearMap.comp_id,hi hx]
  have h : ContDiffOn ℝ 1 (p ∘ F) Ω := by
    rw [show (1 : WithTop ℕ∞) = 0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen dom.isOpen]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,
      (hc.of_le (by simp)).contDiffOn.congr fun x hx => (hd x hx).fderiv⟩
  obtain ⟨H,hH,_,he⟩ := dom.extend_primitive h hc hd
  exact ⟨H,hH,he⟩

end Planar.WallData
