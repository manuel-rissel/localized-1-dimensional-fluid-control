module
public import SingleControl.Theorems.PriorData
public import SingleControl.TransportBridgeScale

/-! # A common short control with individually supported prior controls

The response through the start of the free interval is continuous by
joint continuity of the values of the earlier signal. Compact support
is used only parameter by parameter to identify the physical motion.
-/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open SingleControl.TransportBridge SingleControl.Reflection.Scaling
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]
  {Q : Scalar Ω →L[ℝ] Scalar Ω} {B : K → ℝ → ℝ}
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {Z : C(K,Scalar Ω)}

theorem PriorFamily.add_response (h : PriorFamily T a B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (ha : 0 ≤ a) (ht : a < T)
    (hβ : Window a T L η β)
    (hv : ∀ k, Acts dom c Y φ 0 T (F k) (B k + β) (X k) (Z k)) :
    Response dom p φ 1 T X F (fun k => B k + β) Z := by
  have hB := h.toPointControls
  refine Response.unit hY hφ hne (ha.trans_lt ht)
    (fun k => (hB.valid k).smooth.add hβ.piece.smooth)
    (fun k => (hB.valid k).compact.add hβ.piece.compact) ?_ hv
  intro k
  refine (tsupport_add _ _).trans (union_subset ?_
    (hβ.piece.support.trans (Ioo_subset_Ioo_left ha)))
  simpa only [sub_self] using (hB.valid k).support

variable [CompactSpace K] [T2Space K]

/-- Unit viscosity comparison with the uncontrolled endpoint. -/
theorem point_compare_short (h : Short dom c Y φ Q L) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ 1 T X F B V ∧
      Response dom p φ 1 T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  obtain ⟨b,hab,hb⟩ := exists_between ht
  obtain ⟨W,hW⟩ := hB.initial (dom := dom) hY hφ ha hab hb X F
  have hb' := ha.trans_lt hab
  have hT := hb'.trans hb
  obtain ⟨V,hV,hv⟩ := free_parameters (c := c) (Y := Y) (φ := φ) dom hb' hb W F
  obtain ⟨γ,hγ,δ,hδ,hu⟩ := h.finish hT le_rfl hη he V F
  obtain ⟨t,ht',U,hU⟩ := hv γ hγ δ hδ
  obtain ⟨hbt,hd⟩ := max_lt_iff.mp ht'.1
  have hm := max_lt (hb'.trans hbt) hd
  obtain ⟨β,hβ,Z,hZ⟩ := hu t ⟨hm,ht'.2⟩ U (fun k => (hU k).2)
  have hβ' := hβ.earlier (hab.trans hbt).le
  refine ⟨β,hβ',V,Z,hB.exists_response hY hφ hne hT ?_,
    hB.add_response hY hφ hne ha ht hβ' ?_,fun k => (hZ k).2⟩
  · intro k
    exact add_acts hb'.le hb.le (hW k) (hB.zero hab k) (hV k)
  intro k
  have hp := add_acts hb'.le hbt.le (hW k) (hB.zero hab k) (hU k).1
  exact append_acts (hb'.trans hbt).le ht'.2.le hp (hB.zero (hab.trans hbt) k) hβ (hZ k).1

/-- A single coefficient works over the full compact family at any positive viscosity. -/
theorem point_viscosity_short (h : Short dom c Y φ Q L) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hT := ha.trans_lt ht
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := point_compare_short h hY hφ hne (mul_nonneg hν.le ha)
    (mul_lt_mul_of_pos_left ht hν) hη (div_pos he hν) (ν⁻¹ • X) (R.comp F) (hB.rescale hν)
  refine ⟨amplitude ν β,hβ.scale hν,ν • V,ν • Z,?_,?_,?_⟩
  · simpa only [undo hν] using hV.scale hν hT X F hR
  · simpa only [amplitude_add,undo hν] using hZ.scale hν hT X F hR
  intro k
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hν.le]
  exact (lt_div_iff₀' hν).mp (hc k)

end SingleControl.ClearanceBridge.Vary.Common
