module

public import Planar.Linearised.WallBoundsAtlas
public import Boundary.BoundedReconstruction
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-! # Inverse curl on the full Euclidean Sobolev graph

Apply the Dirichlet regularity theorem with a scalar load of order m.
The first spatial derivatives of the same weak potential are then of
order m+1. The graph of the resulting map is closed because its order-zero
realization is the physical continuous inverse curl.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 650000

def base (m : ℕ) : Graph Ω m →L[ℝ] Scalar Ω :=
  (Lp.compMeasurePreservingₗᵢ ℝ vectorEquiv (coord_volume dom.isOpen)).toContinuousLinearMap.comp
    wkpBaseCoordinateCLM

theorem base_ae {m : ℕ} (U : Graph Ω m) :
    ⇑(base dom m U) =ᵐ[μΩ] baseRepresentative U ∘ vectorEquiv :=
  Lp.coeFn_compMeasurePreserving (wkpBaseCoordinateCLM U) (coord_volume dom.isOpen)

theorem base_injective (m : ℕ) : Function.Injective (base dom m) :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ vectorEquiv
    (coord_volume dom.isOpen)).injective.comp (wkpBaseCoordinateCLM_injective (region_open dom.isOpen))

theorem matches_iff {m : ℕ} (v : Smooth) (U : Graph Ω m) :
    Matches v U ↔ ⇑(base dom m U) =ᵐ[μΩ] v.val := by
  constructor
  · intro h
    refine (base_ae dom U).trans ?_
    filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp h] with x hx
    simpa only [Function.comp_apply,vectorEquiv.symm_apply_apply] using hx
  · intro h
    have he := (base_ae dom U).symm.trans h
    filter_upwards [(inverse_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp he] with x hx
    simpa only [Function.comp_apply,vectorEquiv.apply_symm_apply] using hx

private theorem load_eq {m : ℕ} (U : Graph Ω m) :
    (-U).val (baseIndex 2 m) = euclidLoad dom.isOpen (base dom m U) := by
  change -(wkpBaseCoordinateCLM U) =
    -Lp.compMeasurePreserving vectorEquiv.symm (inverse_volume dom.isOpen) (base dom m U)
  congr 1
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving (base dom m U) (inverse_volume dom.isOpen)).symm
  filter_upwards [(inverse_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp
    (base_ae dom U)] with x hx
  simp only [Function.comp_apply,vectorEquiv.apply_symm_apply] at hx
  exact hx.symm

private theorem stream_velocity {z ψ : Scalar Ω} {D : H Ω} (hw : WeakPoisson z ψ D) :
    curlVelocity dom z = turnField Ω D := by
  obtain ⟨Q,hQ⟩ := h2_of_smooth dom.isOpen dom.bounded dom.smooth _ _ _ hw
  have ht : turnField Ω (Q.val 0) ∈ Solenoidal Ω := by
    rw [hQ]
    exact hw.graph.zeroTrace.tangent
  let v : X Ω := ⟨turnJet Q.val,turnJet_mem Q.property,ht⟩
  have hΔ := laplacian_ae dom.isOpen Q z (by rw [hQ]; exact hw.test)
  have hcurl : curl Ω v = z := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω v.val,turnField_ae (Q.val 1),turnField_ae (Q.val 2),hΔ]
      with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (Q.val 1) x 1 - turnField Ω (Q.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  change val Ω (reconstruction dom.curl_bijective z) = _
  rw [← hcurl,reconstruction_curl]
  exact congrArg (turnField Ω) hQ

/-- No zero boundary condition is imposed on the scalar load. -/
theorem inverse_curl_range {m n : ℕ} (hn : n ≤ m + 1) (i : Fin 2) (U : Graph Ω m) :
    ∃ V : Graph Ω n, base dom n V = component Ω i (curlVelocity dom (base dom m U)) := by
  let z := base dom m U
  obtain ⟨B,_,hb⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨ψ,hw⟩ := hb z
  obtain ⟨u,hu⟩ := atlas_solution (region_open dom.isOpen) (region_bounded dom.bounded)
    (euclidLoad dom.isOpen z)
  obtain ⟨W,hW⟩ := poisson_orders_of_Hk dom.isOpen dom.bounded dom.smooth_graph
    (-U) _ (load_eq dom U) u hu
  have he : baseRepresentative W =ᵐ[volume.restrict (region Ω)] ψ ∘ vectorEquiv.symm := by
    refine hW.trans ?_
    filter_upwards [(inverse_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp
      (atlas_value dom.isOpen hw hu)] with x hx
    simp only [Function.comp_apply,vectorEquiv.apply_symm_apply] at hx
    exact hx.symm
  let V (a : Fin 2) : Graph Ω n :=
    derivativeWordCLM (r := n) [a] (by simp only [List.length_singleton]; omega) W
  have hd (a : Fin 2) : base dom n (V a) = component Ω a (B z) := by
    have ha : (fun x => B z (vectorEquiv.symm x) a) =ᵐ[volume.restrict (region Ω)]
        baseRepresentative (V a) := by
      apply (hw.graph.weak_gradient dom.isOpen a).unique_ae (region_open dom.isOpen)
      unfold V
      rw [baseRepresentative_derivativeWordCLM]
      exact (W.property.hasWeakDerivativeOn_list [a] (by simp)).congr_ae he .rfl
    apply Lp.ext
    filter_upwards [base_ae dom (V a),component_ae Ω a (B z),
      (coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp ha] with x hx hx' ha'
    simp only [Function.comp_apply,vectorEquiv.symm_apply_apply] at ha'
    exact hx.trans (ha'.symm.trans hx'.symm)
  change ∃ W : Graph Ω n, base dom n W = component Ω i (curlVelocity dom z)
  rw [stream_velocity dom hw]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine ⟨-V 1,?_⟩
    rw [map_neg,hd]
    apply Lp.ext
    filter_upwards [component_ae Ω 0 (turnField Ω (B z)),turnField_ae (B z),
      component_ae Ω 1 (B z),Lp.coeFn_neg (component Ω 1 (B z))] with x ha hb hc hd'
    rw [ha,hb,turn_zero,hd',Pi.neg_apply,hc]
  · refine ⟨V 0,?_⟩
    rw [hd]
    apply Lp.ext
    filter_upwards [component_ae Ω 1 (turnField Ω (B z)),turnField_ae (B z),
      component_ae Ω 0 (B z)] with x ha hb hc
    rw [ha,hb,turn_one,hc]

theorem closed_lift {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] G) (j : F →L[ℝ] G) (hj : Function.Injective j)
    (h : ∀ x, ∃ y, j y = T x) :
    ∃ R : E →L[ℝ] F, ∀ x, j (R x) = T x := by
  choose f hf using h
  let L : E →ₗ[ℝ] F := {
    toFun := f
    map_add' := fun x y => hj (by rw [hf, map_add, map_add, hf, hf])
    map_smul' := fun c x => hj (by simp only [RingHom.id_apply, hf, map_smul]) }
  have hc : IsClosed (L.graph : Set (E × F)) := by
    have he : (L.graph : Set (E × F)) = {p | T p.1 = j p.2} := by
      ext p
      change p.2 = f p.1 ↔ T p.1 = j p.2
      rw [← hf,hj.eq_iff,eq_comm]
    rw [he]
    exact isClosed_eq (T.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hc,hf⟩

/-- Bounded inverse curl, component by component, including the gain
of one spatial derivative at the top order. -/
theorem graph_biot {m n : ℕ} (hn : n ≤ m + 1) (i : Fin 2) :
    ∃ R : Graph Ω m →L[ℝ] Graph Ω n, ∀ U,
      base dom n (R U) = component Ω i (curlVelocity dom (base dom m U)) :=
  closed_lift (((component Ω i).comp (curlVelocity dom)).comp (base dom m))
    (base dom n) (base_injective dom n) (inverse_curl_range dom hn i)

end Planar.Linearised.Wall.Sobolev
