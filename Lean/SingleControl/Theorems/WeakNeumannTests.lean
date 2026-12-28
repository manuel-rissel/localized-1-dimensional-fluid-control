module
public import SingleControl.Theorems.WeakNeumannFlux
public import Planar.InteriorProof.WallBound
public import Planar.InteriorProof.WallFlux
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Cartesian representatives for the scalar Sobolev tests -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary Planar.Interior
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {z : H¹(region Ω)} {φ : Plane → ℝ}

def scalar (dom : Domain Ω Γ) :
    Lp ℝ 2 (volume.restrict (region Ω)) →ₗᵢ[ℝ] Scalar Ω :=
  Lp.compMeasurePreservingₗᵢ ℝ vectorEquiv (coord_volume dom.isOpen)

theorem scalar_ae (dom : Domain Ω Γ) (u : Lp ℝ 2 (volume.restrict (region Ω))) :
    ⇑(scalar dom u) =ᵐ[volume.restrict Ω] u ∘ vectorEquiv :=
  Lp.coeFn_compMeasurePreserving u (coord_volume dom.isOpen)

def base (dom : Domain Ω Γ) : H¹(region Ω) →L[ℝ] Scalar Ω :=
  (scalar dom).toContinuousLinearMap.comp wkpBaseCoordinateCLM

def diff (dom : Domain Ω Γ) (i : Fin 2) : H¹(region Ω) →L[ℝ] Scalar Ω :=
  (scalar dom).toContinuousLinearMap.comp (wkpCoordinateCLM (singleDerivIndex 2 i))

theorem base_le (dom : Domain Ω Γ) (z : H¹(region Ω)) : ‖base dom z‖ ≤ ‖z‖ :=
  ((scalar dom).norm_map (wkpBaseCoordinateCLM z)).trans_le (wkpBaseCoordinateCLM_norm_le z)

theorem diff_le (dom : Domain Ω Γ) (z : H¹(region Ω)) (i : Fin 2) :
    ‖diff dom i z‖ ≤ ‖z‖ :=
  ((scalar dom).norm_map _).trans_le (wkpCoordinateCLM_norm_le (singleDerivIndex 2 i) z)

theorem diff_ae (dom : Domain Ω Γ) (z : H¹(region Ω)) (i : Fin 2) :
    ⇑(diff dom i z) =ᵐ[volume.restrict Ω] fun x => grad dom z x i := by
  have hh : ∀ᵐ x ∂volume.restrict (region Ω),
      wkpCoordinateCLM (singleDerivIndex 2 i) z x = (∇ z) x i :=
    (wkpGradientCLM_apply_ae z).mono fun _ hx => (hx i).symm
  filter_upwards [scalar_ae dom (wkpCoordinateCLM (singleDerivIndex 2 i) z),
    (coord_volume dom.isOpen).quasiMeasurePreserving.ae hh,pull_ae dom.isOpen (∇ z)]
      with x hx he hg
  exact hx.trans (he.trans (congrArg (fun v : Vec => v i) hg.symm))

/-- A smooth ambient test represents the scalar and its two derivatives. -/
structure Restricts (dom : Domain Ω Γ) (z : H¹(region Ω)) (φ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  value : ⇑(base dom z) =ᵐ[volume.restrict Ω] φ
  derivative : ∀ i : Fin 2, ⇑(diff dom i z) =ᵐ[volume.restrict Ω]
    fun x => fderiv ℝ φ x (axis i)

theorem restricts_euclidean (dom : Domain Ω Γ) {q : Vec → ℝ}
    (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    Restricts dom (mkWkpSpaceOnOfContDiff q hq hk) (q ∘ vectorEquiv) := by
  refine ⟨hq.comp vectorEquiv.contDiff,?_,?_⟩
  · have he := mkWkpSpaceOnOfContDiff_apply_ae (Ω := region Ω) (p := 2) q hq hk (baseIndex 2 1)
    rw [baseIndex_toList] at he
    exact (scalar_ae dom _).trans ((coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp he)
  intro i
  have he := mkWkpSpaceOnOfContDiff_apply_ae (Ω := region Ω) (p := 2) q hq hk (singleDerivIndex 2 i)
  rw [singleDerivIndex_toList] at he
  refine (scalar_ae dom _).trans (((coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp he).trans ?_)
  filter_upwards with x
  rw [fderiv_comp _ (hq.differentiable (by simp) _) (vectorEquiv.differentiable _),
    vectorEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e_axis]
  rfl

theorem restricts_test (dom : Domain Ω Γ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ z, Restricts dom z φ := by
  have h := restricts_euclidean dom (hφ.comp vectorEquiv.symm.contDiff)
    (hk.comp_homeomorph vectorEquiv.symm.toHomeomorph)
  rw [show (φ ∘ vectorEquiv.symm) ∘ vectorEquiv = φ by ext x; simp] at h
  exact ⟨_,h⟩

theorem approximation (dom : Domain Ω Γ) (z : H¹(region Ω)) :
    ∃ v : ℕ → H¹(region Ω), Tendsto v atTop (𝓝 z) ∧ ∀ n, ∃ φ, Restricts dom (v n) φ := by
  have hg : HasContDiffGraphBoundary 2 (region Ω) := dom.graphBoundary
  obtain ⟨atlas,_,_⟩ := hg.exists_c1ExtensionAtlas (by norm_num)
    (region_open dom.isOpen) (region_bounded dom.bounded)
  obtain ⟨q,hq,hk,ht⟩ := SobolevSpace.Extension.C1.approximation_W1pSpaceOn
    (hΩ := atlas) (by norm_num) z
  exact ⟨fun n => mkWkpSpaceOnOfContDiff (q n) (hq n) (hk n),
    tendsto_iff_norm_sub_tendsto_zero.mpr ht,fun n => ⟨_,restricts_euclidean dom (hq n) (hk n)⟩⟩

end SingleControl.Theorems.WeakNeumann
