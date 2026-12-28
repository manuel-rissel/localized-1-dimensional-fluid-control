module

public import Planar.Linearised.WallBoundsBiot
public import Mathlib.Topology.TietzeExtension

/-! # Sobolev representatives on the closed fluid region

The completion in the spatial jet norm embeds as a closed subspace of
the weak-derivative graph. Its H² realization has continuous values up
to the wall, and a scalar belonging to all orders admits a smooth
representative by the local extension of the whole classical family.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (sample restrictTo read_ae)
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 650000

theorem graph_lift (m : ℕ) :
    ∃ J : State dom m →L[ℝ] Graph Ω m, ∀ v, base dom m (J v) = scalar dom m v := by
  obtain ⟨C,_,h⟩ := graph_le dom m
  refine extend_lift (inclusion dom m) (inclusion_dense dom m) (scalar dom m)
    (base dom m) (base_injective dom m) (C := C) ?_
  rintro ⟨_,v,rfl⟩
  obtain ⟨U,hU⟩ := graph_exists dom m v
  exact ⟨U,h v U hU,Lp.ext (((matches_iff dom v U).mp hU).trans (scalar_ae dom m v).symm)⟩

def toGraph (m : ℕ) : State dom m →L[ℝ] Graph Ω m := (graph_lift dom m).choose

theorem base_toGraph (m : ℕ) (v : State dom m) :
    base dom m (toGraph dom m v) = scalar dom m v := (graph_lift dom m).choose_spec v

theorem toGraph_closed (m : ℕ) : Topology.IsClosedEmbedding (toGraph dom m) := by
  obtain ⟨C,hC,h⟩ := jet_le dom m
  have hb (v : State dom m) : ‖v‖ ≤ C * ‖toGraph dom m v‖ := by
    refine (dense dom m).induction_on v (isClosed_le continuous_norm
      (continuous_const.mul (toGraph dom m).continuous.norm)) ?_
    intro w
    apply h w
    rw [matches_iff dom,base_toGraph]
    exact scalar_ae dom m w
  exact ((toGraph dom m).antilipschitz_of_bound (K := ⟨C,hC⟩) hb).isClosedEmbedding
    (toGraph dom m).uniformContinuous

theorem smooth_representative (z : Scalar Ω)
    (hz : ∀ m, ∃ v : State dom m, scalar dom m v = z) :
    ∃ u : Smooth, ⇑z =ᵐ[μΩ] u.val := by
  have ha : AllOrders Ω (z ∘ vectorEquiv.symm) := by
    intro k
    obtain ⟨v,hv⟩ := hz (k+2)
    let U := toGraph dom (k+2) v
    have he : base dom (k+2) U = z := (base_toGraph dom _ v).trans hv
    refine ⟨U,?_⟩
    rw [←he]
    filter_upwards [(inverse_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp
      (base_ae dom U)] with y hy
    simpa only [Function.comp_apply,vectorEquiv.apply_symm_apply] using hy.symm
  obtain ⟨p,hp,hc⟩ := dom.classical_family ha
  have hi := (partial_smooth (region_open dom.isOpen) p hc.1 hc.2).comp
    vectorEquiv.contDiff.contDiffOn (mapsTo_image _ Ω)
  obtain ⟨g,hg,he⟩ := global_of_local dom.isOpen hi (dom.local_smooth_extension p hc)
  refine ⟨⟨g,hg⟩,?_⟩
  filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hp,
    ae_restrict_mem dom.isOpen.measurableSet] with x hx hΩ
  simp only [Function.comp_apply,vectorEquiv.symm_apply_apply] at hx
  exact hx.trans (he hΩ).symm

theorem sample_injective : Function.Injective (sample (E := ℝ) dom 2) := by
  intro f g h
  obtain ⟨F,rfl⟩ := ContinuousMap.exists_restrict_eq
    (show IsClosed (WallData.region dom) from isClosed_closure) f
  obtain ⟨G,rfl⟩ := ContinuousMap.exists_restrict_eq
    (show IsClosed (WallData.region dom) from isClosed_closure) g
  have he : (F : Plane → ℝ) =ᵐ[μΩ] G := by
    change WallData.read dom F.continuous = WallData.read dom G.continuous at h
    exact (read_ae dom F.continuous).symm.trans (h.symm ▸ read_ae dom G.continuous)
  have ho := Measure.eqOn_open_of_ae_eq he dom.isOpen F.continuous.continuousOn
    G.continuous.continuousOn
  exact ContinuousMap.ext fun x => ho.closure F.continuous G.continuous x.property

theorem values_exists :
    ∃ R : State dom 2 →L[ℝ] C(WallData.region dom,ℝ),
      ∀ v, sample dom 2 (R v) = scalar dom 2 v := by
  apply closed_lift (scalar dom 2) (sample dom 2) (sample_injective dom)
  intro v
  let U := toGraph dom 2 v
  obtain ⟨g,hg,he⟩ := h2_continuous dom.isOpen dom.bounded (dom.smooth_graph 2) U
  refine ⟨restrictTo dom (hg.comp vectorEquiv.continuous),?_⟩
  rw [← base_toGraph dom]
  exact Lp.ext ((read_ae dom (hg.comp vectorEquiv.continuous)).trans
    ((base_ae dom U).trans ((coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp he)).symm)

def values : State dom 2 →L[ℝ] C(WallData.region dom,ℝ) := (values_exists dom).choose

theorem values_smooth (v : Smooth) :
    values dom (ofSmooth dom 2 v) = restrictTo dom (smooth v).continuous := by
  apply sample_injective dom
  exact ((values_exists dom).choose_spec _).trans
    (Lp.ext ((scalar_ae dom 2 v).trans (read_ae dom (smooth v).continuous).symm))

end Planar.Linearised.Wall.Sobolev
