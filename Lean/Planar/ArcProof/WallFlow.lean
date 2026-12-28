module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.WallDepth
public import Boundary.VectorEquiv
public import Mathlib.Topology.Connected.Clopen

/-!
# Unit-speed motion along the whole boundary

A smooth defining function with unit outward gradient gives a steady
Hamiltonian vector field. Its flow preserves the fluid and hence the
wall. On the wall it runs in the prescribed arclength orientation.
-/

@[expose] public noncomputable section
namespace Planar.ArcControl

open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

/-- A global flow with a boundary-normalized Hamiltonian. -/
structure WallMotion (dom : Domain Ω Γ) where
  ψ : Plane → ℝ
  smooth : ContDiff ℝ ∞ ψ
  region : ∀ x, x ∈ Ω ↔ ψ x < 0
  wall : ∀ x ∈ frontier Ω, ψ x = 0 ∧ gradient ψ x = WallDepth.wallNormal dom x
  flow : Extension.Flow (closure Ω) ψ

namespace WallMotion

theorem exists_motion (dom : Domain Ω Γ) : Nonempty (WallMotion dom) := by
  obtain ⟨ψ,hψ,_,hΩ,hw⟩ := dom.wall_function
  obtain ⟨f⟩ := Extension.exists_extension dom.bounded.closure ψ hψ
  exact ⟨⟨ψ,hψ,hΩ,hw,f⟩⟩

variable {dom : Domain Ω Γ} (w : WallMotion dom)

def path (x : Plane) (t : ℝ) : Plane := w.flow.Φ t x

@[simp] theorem path_zero (x : Plane) : w.path x 0 = x :=
  w.flow.identity _

theorem path_add (x : Plane) (s t : ℝ) : w.path x (s+t) = w.path (w.path x t) s :=
  w.flow.group _ _ _

theorem path_smooth (x : Plane) : ContDiff ℝ ∞ (w.path x) :=
  w.flow.joint.comp (contDiff_id.prodMk contDiff_const)

theorem curve (x : Plane) (t : ℝ) : HasDerivAt (w.path x) (w.flow.Z (w.path x t)) t :=
  w.flow.curve x t

/-- Preservation of the interior needs agreement with the Hamiltonian
field only on the closure. Each negative level set of the Hamiltonian
is simultaneously open and closed in time along a trajectory. -/
theorem inside {x : Plane} (hx : x ∈ Ω) (t : ℝ) : w.path x t ∈ Ω := by
  let g := w.ψ ∘ w.path x
  have hg : ContDiff ℝ ∞ g := w.smooth.comp (w.path_smooth x)
  have neg := (w.region x).mp hx
  have hd (s : ℝ) (hs : g s < 0) : deriv g s = 0 := by
    have hh := (w.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (w.curve x s)
    rw [show deriv g s = _ from hh.deriv,
      w.flow.agree _ (subset_closure ((w.region _).mpr hs)),
      FlowAnalysis.PhysicalStress.clm_apply_coordinates]
    simp [Extension.field]
    ring
  have hc : IsClopen {s | g s = w.ψ x} := by
    refine ⟨isClosed_eq hg.continuous continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro s hs
    change g s = w.ψ x at hs
    obtain ⟨a,b,hs',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hg.continuous.continuousAt.eventually (gt_mem_nhds (hs.trans_lt neg)))
    filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
      (hg.differentiable (by simp)).differentiableOn (fun v hv => hd v (hh hv)) hu hs').trans hs
  have h0 : g 0 = w.ψ x := by simp [g]
  have he : g t = w.ψ x := show t ∈ {s | g s = w.ψ x} by rw [hc.eq_univ ⟨0,h0⟩]; trivial
  exact (w.region _).mpr (he.trans_lt neg)

def shift (t : ℝ) : Plane ≃ₜ Plane where
  toFun x := w.path x t
  invFun x := w.path x (-t)
  left_inv x := by dsimp; rw [← w.path_add,neg_add_cancel,w.path_zero]
  right_inv x := by dsimp; rw [← w.path_add,add_neg_cancel,w.path_zero]
  continuous_toFun := w.flow.joint.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := w.flow.joint.continuous.comp (continuous_const.prodMk continuous_id)

theorem on_wall {x : Plane} (hx : x ∈ frontier Ω) (t : ℝ) :
    w.path x t ∈ frontier Ω := by
  have him : (w.shift t) '' Ω = Ω := by
    refine Subset.antisymm (image_subset_iff.mpr (fun z hz => w.inside hz t)) ?_
    exact fun z hz => ⟨(w.shift t).symm z,w.inside hz (-t),(w.shift t).apply_symm_apply z⟩
  have h := (w.shift t).image_frontier Ω
  rw [him] at h
  exact (show (w.shift t) x ∈ frontier Ω by rw [← h]; exact mem_image_of_mem _ hx)

theorem normal {x : Plane} (hx : x ∈ frontier Ω) :
    ‖gradient w.ψ x‖ = 1 := by
  obtain ⟨ρ,hs,h₀,hn,hw⟩ := dom.smooth x hx
  rw [(w.wall _ hx).2, WallDepth.wallNormal_eq dom hx hs h₀ hn hw,
    norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem vector_field {x : Plane} (hx : x ∈ frontier Ω) :
    vector (w.flow.Z x) = turn (gradient w.ψ x) := by
  rw [w.flow.agree _ hx.1]
  ext i
  fin_cases i <;> simp [vector,Extension.field]

theorem oriented {x : Plane} (hx : x ∈ frontier Ω) (t : ℝ) :
    vector (deriv (w.path x) t) = turn (gradient w.ψ (w.path x t)) := by
  rw [(w.curve x t).deriv,w.vector_field (w.on_wall hx t)]

end WallMotion
end Planar.ArcControl
