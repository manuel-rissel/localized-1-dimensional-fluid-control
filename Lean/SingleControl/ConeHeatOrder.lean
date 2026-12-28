module
public import SingleControl.ConeHeatStrong
public import PDE.Spaces.Sobolev.Calculus.Product.HigherOrder
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ZeroOrder

/-! # Sobolev orders of the reduced vorticity and its gradient -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ} {f g : Plane → ℝ} {z u : Scalar Ω} {G : H Ω}

/-- Ordinary Sobolev regularity in Euclidean coordinates. -/
def Order (Ω : Set Plane) (k : ℕ) (f : Plane → ℝ) : Prop :=
  ∃ U : W^{k,2}(region Ω),
    baseRepresentative U =ᵐ[volume.restrict (region Ω)] f ∘ vectorEquiv.symm

theorem Order.congr (hf : Order Ω k f) (h : Domain Ω Γ) (he : f =ᵐ[volume.restrict Ω] g) :
    Order Ω k g := by
  obtain ⟨U,hU⟩ := hf
  exact ⟨U,hU.trans ((inverse_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp he)⟩

theorem Order.add (hf : Order Ω k f) (hg : Order Ω k g) : Order Ω k (f+g) := by
  obtain ⟨U,hU⟩ := hf
  obtain ⟨V,hV⟩ := hg
  exact ⟨U+V,(baseRepresentative_add_ae U V).trans (hU.add hV)⟩

theorem Order.smul (hf : Order Ω k f) (a : ℝ) : Order Ω k (a • f) := by
  obtain ⟨U,hU⟩ := hf
  exact ⟨a • U,(baseRepresentative_smul_ae a U).trans (hU.const_smul a)⟩

theorem order_zero (h : Domain Ω Γ) (z : Scalar Ω) : Order Ω 0 z := by
  let U := Lp.compMeasurePreserving vectorEquiv.symm (inverse_volume h.isOpen) z
  exact ⟨lpToZeroOrder U,Lp.coeFn_compMeasurePreserving z (inverse_volume h.isOpen)⟩

theorem order_smooth (h : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (k : ℕ) : Order Ω k f :=
  exists_HkSpaceOn_of_contDiff_of_isBounded (region_bounded h.bounded) _
    ((hf.comp vectorEquiv.symm.contDiff).of_le (by exact_mod_cast le_top))

theorem Order.component (hu : Order Ω (k+1) u) (h : Domain Ω Γ)
    (hg : DirichletGraph u G) (i : Fin 2) : Order Ω k (fun x => G x i) := by
  obtain ⟨U,hU⟩ := hu
  refine ⟨derivativeWordCLM (r := k) [i] (by simp [add_comm]) U,?_⟩
  rw [baseRepresentative_derivativeWordCLM]
  exact ((U.property.hasWeakDerivativeOn_list [i] (by simp)).congr_ae hU .rfl).unique_ae
    (region_open h.isOpen) (hg.weak_gradient h.isOpen i)

theorem Order.mul (hg : Order Ω k g) (h : Domain Ω Γ) (hk : 0 < k)
    (hf : ContDiff ℝ ∞ f) : Order Ω k (f*g) := by
  obtain ⟨U,hU⟩ := hg
  have hc : ContDiff ℝ k (f ∘ vectorEquiv.symm) :=
    (hf.comp vectorEquiv.symm.contDiff).of_le (by exact_mod_cast le_top)
  have hb : ContDiffUpToBoundary k (f ∘ vectorEquiv.symm) (region Ω) := by
    refine ⟨hc.contDiffOn,?_⟩
    intro a ha
    exact ((region_bounded h.bounded).isCompact_closure.uniformContinuousOn_of_continuous
      (PDE.contDiff_iteratedPartialDeriv_of_le hc a ha).continuous.continuousOn).mono subset_closure
  let A := hb.toWkpSpaceOn (region_open h.isOpen) (region_bounded h.bounded) ⊤
  have hA : baseRepresentative A =ᵐ[volume.restrict (region Ω)] f ∘ vectorEquiv.symm :=
    hb.toWkpSpaceOn_base_ae (region_open h.isOpen) (region_bounded h.bounded) ⊤
  obtain ⟨V,hV⟩ := WkpSpaceOn.exists_mul_WkTop_WkTwo k hk (region_open h.isOpen) A U
  exact ⟨V,hV.trans (hA.mul hU)⟩

theorem Order.lower {m : ℕ} (hf : Order Ω k f) (hm : m ≤ k) : Order Ω m f := by
  obtain ⟨U,hU⟩ := hf
  exact ⟨lowerOrderCLM hm U,by rw [baseRepresentative_lowerOrderCLM]; exact hU⟩

theorem Order.elliptic (hz : Order Ω k z) (h : Domain Ω Γ)
    (hw : WeakPoisson z u G) : Order Ω (k+2) u := by
  obtain ⟨Z,hZ⟩ := hz
  have he : (((-Z) : WkpAmbientOn 2 k 2 (region Ω)) (baseIndex 2 k) :
      DerivLp 2 2 (region Ω)) = euclidLoad h.isOpen z := by
    change -(Z.val (baseIndex 2 k)) = -Lp.compMeasurePreserving vectorEquiv.symm
      (inverse_volume h.isOpen) z
    exact congrArg Neg.neg (Lp.ext (hZ.trans
      (Lp.coeFn_compMeasurePreserving z (inverse_volume h.isOpen)).symm))
  obtain ⟨v,hv⟩ := atlas_solution (region_open h.isOpen) (region_bounded h.bounded)
    (euclidLoad h.isOpen z)
  obtain ⟨U,hU⟩ := poisson_orders_of_Hk h.isOpen h.bounded h.smooth_graph (-Z) _ he v hv
  refine ⟨U,hU.trans ?_⟩
  have he' := atlas_value h.isOpen hw hv
  filter_upwards [(inverse_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp he'] with x hx
  simp only [Function.comp_apply,vectorEquiv.apply_symm_apply] at hx
  exact hx.symm

end SingleControl.Cone.Passive
