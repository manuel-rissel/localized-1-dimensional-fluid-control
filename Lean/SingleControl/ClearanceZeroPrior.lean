module
public import SingleControl.TransportZeroPhysical
public import SingleControl.TransportBridgeScale

/-! # Appending a normal control with identically zero vorticity trace

The prior problems and the appended problems both keep the given body
force. Viscosity rescaling leaves the total flux and primitive unchanged.
-/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Wall SingleControl.Reset SingleControl.Reflection.Scaling

variable {Ω Γ : Set Plane} {ν T a η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]
  {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K] {B : K → ℝ → ℝ}

theorem Short.compare_zero (h : Short dom c Y 0 Q L) (hY : ProfileLift p Y)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p 0 1 T X F B V ∧
      Response dom p 0 1 T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hφ : Inlet.Trace c 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨b,hab,hb⟩ := exists_between ht
  obtain ⟨W,hW⟩ := hB.initial (dom := dom) hY hφ ha hab hb X F
  have hb' := ha.trans_lt hab
  have hT := hb'.trans hb
  obtain ⟨V,hV,hv⟩ := free_parameters (c := c) (Y := Y) (φ := 0) dom hb' hb W F
  obtain ⟨γ,hγ,δ,hδ,hu⟩ := h.finish hT le_rfl hη he V F
  obtain ⟨t,ht',U,hU⟩ := hv γ hγ δ hδ
  obtain ⟨hbt,hd⟩ := max_lt_iff.mp ht'.1
  have hm := max_lt (hb'.trans hbt) hd
  obtain ⟨β,hβ,Z,hZ⟩ := hu t ⟨hm,ht'.2⟩ U (fun k => (hU k).2)
  have hβ' := hβ.earlier (hab.trans hbt).le
  obtain ⟨_,hA⟩ := hB.background
  have hs (k : K) : tsupport (B k) ⊆ Ioo 0 T := by simpa only [sub_self] using (hA.valid k).support
  refine ⟨β,hβ',V,Z,?_,?_,fun k => (hZ k).2⟩
  · intro k G hg
    have hp := add_acts hb'.le hb.le (hW k) (hB.zero hab k) (hV k)
    exact physical_zero (hp.force le_rfl le_rfl hg) hY hφ hT (hA.valid k).smooth
      (hA.valid k).compact (hs k) hg
  intro k G hg
  have hp := add_acts hb'.le hbt.le (hW k) (hB.zero hab k) (hU k).1
  have hz := append_acts (hb'.trans hbt).le ht'.2.le hp (hB.zero (hab.trans hbt) k) hβ (hZ k).1
  exact physical_zero (hz.force le_rfl le_rfl hg) hY hφ hT
    ((hA.valid k).smooth.add hβ'.piece.smooth)
    ((hA.valid k).compact.add hβ'.piece.compact)
    ((tsupport_add _ _).trans (union_subset (hs k)
      (hβ'.piece.support.trans (Ioo_subset_Ioo_left ha)))) hg

theorem Short.viscosity_zero (h : Short dom c Y 0 Q L) (hY : ProfileLift p Y)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p 0 ν T X F B V ∧
      Response dom p 0 ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hT := ha.trans_lt ht
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := h.compare_zero hY (mul_nonneg hν.le ha)
    (mul_lt_mul_of_pos_left ht hν) hη (div_pos he hν) (ν⁻¹ • X) (R.comp F) (hB.rescale hν)
  refine ⟨amplitude ν β,hβ.scale hν,ν • V,ν • Z,?_,?_,?_⟩
  · simpa only [undo hν] using hV.scale hν hT X F hR
  · simpa only [amplitude_add,undo hν] using hZ.scale hν hT X F hR
  intro k
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hν.le]
  exact (lt_div_iff₀' hν).mp (hc k)

end SingleControl.TransportBridge
