module
public import SingleControl.ConeHeatObserve

/-! # Ambient representatives of the passive evolution and its time derivative -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {M : Scalar Ω →L[ℝ] H Ω} {α : ℝ → ℝ} {Z : ℝ → Scalar Ω}

open SingleControl.Pulse.Cartesian (potentialMap potential_weak)
variable {Y : Plane → Plane}

open SingleControl.Pulse.Cartesian (laplace)

theorem smooth_of_orders (h : Domain Ω Γ) {z : Scalar Ω}
    (ha : AllOrders Ω (z ∘ vectorEquiv.symm)) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ ⇑z =ᵐ[volume.restrict Ω] u := by
  obtain ⟨p,hp,hc⟩ := h.classical_family ha
  have hi := (partial_smooth (region_open h.isOpen) p hc.1 hc.2).comp
    vectorEquiv.contDiff.contDiffOn (mapsTo_image _ _)
  obtain ⟨u,hu,he⟩ := global_of_local h.isOpen hi (h.local_smooth_extension p hc)
  refine ⟨u,hu,?_⟩
  filter_upwards [(coord_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp hp,
    ae_restrict_mem h.isOpen.measurableSet] with x hx hy
  simp only [Function.comp_apply,vectorEquiv.symm_apply_apply] at hx
  exact hx.trans (he.symm hy)

namespace SmoothPath
variable (p : SmoothPath T M α Z)

theorem inverse (h : Domain Ω Γ) (ht : t ∈ Icc 0 T) :
    p.u t = potentialMap h (p.load t) := by
  obtain ⟨_,hw,_⟩ := potential_weak h (p.load t)
  exact ((p.poisson t ht).unique h.isOpen h.bounded hw).1

theorem inverse_time (h : Domain Ω Γ) (ha : ContDiff ℝ ∞ α)
    (hz : ContDiffOn ℝ ∞ Z (Ioo 0 T)) (ht : t ∈ Ioo 0 T) :
    p.v t = potentialMap h (deriv p.load t) := by
  have he : p.u =ᶠ[𝓝 t] potentialMap h ∘ p.load := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using p.inverse h (Ioo_subset_Icc_self hs)
  have hd := ((p.load_smooth ha hz).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  exact (p.time t ht).unique (((potentialMap h).hasFDerivAt.comp_hasDerivAt
    t hd.hasDerivAt).congr_of_eventuallyEq he)

theorem spatial (h : Domain Ω Γ) (a : Field M Y) (ha : ContDiff ℝ ∞ α)
    (hz : ∀ k, TimeOrder Ω T k Z) (ht : t ∈ Ioo 0 T) :
    ∃ u v : Plane → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      ⇑(p.u t) =ᵐ[volume.restrict Ω] u ∧ ⇑(p.v t) =ᵐ[volume.restrict Ω] v ∧
      ⇑(p.G t) =ᵐ[volume.restrict Ω] gradient u ∧ ∀ x ∈ frontier Ω, u x = 0 := by
  obtain ⟨u,hu,he⟩ := smooth_of_orders h (p.orders h a ha hz ht)
  have hg := (p.poisson _ (Ioo_subset_Icc_self ht)).graph.zeroTrace
  have hG := hg.classical h.isOpen h.bounded hu he
  have hv : AllOrders Ω (p.v t ∘ vectorEquiv.symm) := by
    intro k
    have ho := ((p.regular h a ha hz k).order 1 t ht).elliptic h
      (p.poisson_time h ha (hz 0).smooth 1 ht)
    rw [iteratedDeriv_one,(p.time t ht).deriv] at ho
    exact ho
  obtain ⟨v,hv,he'⟩ := smooth_of_orders h hv
  exact ⟨u,v,hu,hv,he,he',hG,h.wall_value hg hu he hG⟩

theorem equation (h : Domain Ω Γ) (a : Field M Y) (ht : t ∈ Ioo 0 T)
    {u v F : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hv : Continuous v) (hf : Continuous F)
    (he : ⇑(p.u t) =ᵐ[volume.restrict Ω] u)
    (he' : ⇑(p.v t) =ᵐ[volume.restrict Ω] v)
    (hz : ⇑(Z t) =ᵐ[volume.restrict Ω] F) {x : Plane} (hx : x ∈ Ω) :
    v x = laplace u x - α t * fderiv ℝ u x (Y x) - F x := by
  have hp := p.poisson _ (Ioo_subset_Icc_self ht)
  have hG := hp.graph.zeroTrace.classical h.isOpen h.bounded hu he
  let g := fun x => v x + α t * fderiv ℝ u x (Y x) + F x
  have hg : Continuous g :=
    (hv.add (continuous_const.mul ((hu.continuous_fderiv (by simp)).clm_apply
      a.smooth.continuous))).add hf
  have h₀ : ⇑(p.v t + α t • M.adjoint (p.G t) + Z t : Scalar Ω)
      =ᵐ[volume.restrict Ω] g := by
    filter_upwards [Lp.coeFn_add (p.v t + α t • M.adjoint (p.G t)) (Z t),
      Lp.coeFn_add (p.v t) (α t • M.adjoint (p.G t)),Lp.coeFn_smul (α t) (M.adjoint (p.G t)),
      he',hz,a.adjoint h (p.G t),hG] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,h₄,h₅,h₆,h₇,
      Planar.WallData.gradient_pair]
    rfl
  have hh : laplace u x = g x := (hp.classical h.isOpen h.bounded hu he hg h₀).2 x hx
  rw [hh]
  unfold g
  ring

end SmoothPath
end SingleControl.Cone.Passive
