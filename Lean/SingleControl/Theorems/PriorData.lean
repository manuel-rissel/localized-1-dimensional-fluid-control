module
public import SingleControl.Theorems.CycleSmooth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preceding controls without a common initial silence interval -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ : ℝ → ℝ} {K : Type} [TopologicalSpace K] {B D' : K → ℝ → ℝ}


/-- Smoothness and compact support hold separately at each parameter.
Joint continuity of the values suffices. -/
structure PointControls (T : ℝ) (B : K → ℝ → ℝ) : Prop where
  valid : ∀ k, LocalizedBoundary.Control T T (B k)
  joint : Continuous (fun q : K × ℝ => B q.1 q.2)

/-- A common final interval is free. There is no common lower bound on
the first time the preceding control is active. -/
structure PriorFamily (T a : ℝ) (B : K → ℝ → ℝ) : Prop extends PointControls T B where
  off : ∀ k t, a < t → B k t = 0

theorem priorFamily_of_prior (h : Prior T a B) : PriorFamily T a B := by
  obtain ⟨_,hh⟩ := h.background
  exact ⟨⟨hh.valid,by simpa only [iteratedDeriv_zero] using hh.joint 0⟩,h.off⟩

theorem PriorFamily.zero (h : PriorFamily T a B) (hab : a < b) (k : K)
    (t : ℝ) (ht : b ≤ t) : B k t = 0 := h.off k t (hab.trans_le ht)

theorem PriorFamily.rescale (h : PriorFamily T a B) (hν : 0 < ν) :
    PriorFamily (ν*T) (ν*a) (fun k => amplitude ν⁻¹ (B k)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k
    have hv := h.valid k
    have hs := amplitude_support (inv_pos.mpr hν) (Subset.refl (tsupport (B k)))
    have hi := hv.support
    rw [sub_self] at hi
    refine ⟨contDiff_const.mul (hv.smooth.comp (contDiff_const.mul contDiff_id)),
      (IsCompact.image (s := tsupport (B k)) hv.compact
        (continuous_id.div_const ν⁻¹ : Continuous (fun s : ℝ => s/ν⁻¹))).of_isClosed_subset
          (isClosed_tsupport _) hs,hs.trans ?_⟩
    rw [sub_self]
    rintro _ ⟨t,ht,rfl⟩
    change t/ν⁻¹ ∈ Ioo 0 (ν*T)
    rw [div_inv_eq_mul,mul_comm t]
    exact ⟨mul_pos hν (hi ht).1,mul_lt_mul_of_pos_left (hi ht).2 hν⟩
  · exact continuous_const.mul
      (h.joint.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
  intro k t ht
  have ht' : a < ν⁻¹*t := by
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀' hν).mpr ht
  rw [amplitude,h.off k _ ht',mul_zero]

theorem PriorFamily.initial [CompactSpace K] (h : PriorFamily T a B)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ W : C(K,Scalar Ω), ∀ k, Acts dom c Y φ 0 b (F k) (B k) (X k) (W k) := by
  have hb' := ha.trans_lt hab
  obtain ⟨r,hr,hr'⟩ := exists_between hab
  have hr₀ := ha.trans hr.le
  obtain ⟨f,hf⟩ := joint_drive (a := 0) le_rfl hb'.le (by rw [zero_add]; exact hb.le) F
  obtain ⟨G,hG⟩ := traces hφ h.joint b
  obtain ⟨Z,hZ⟩ := JointWall.response dom hY h.joint X f G hr₀ hr'
    (fun k => idle_trace hr₀ (hG k) (h.zero hr k))
  refine ⟨Z,fun k => ?_⟩
  have hh := (hZ k).acts (a := 0) (F := ⇑(F k)) (β := B k) hY
    (h.valid k).smooth.continuous hb' (hG k) (hf k) (fun _ => by rw [zero_add])
  rw [zero_add] at hh
  exact hh

theorem PriorFamily.exists_response (h : PriorFamily T a B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hT : 0 < T)
    {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {Z : C(K,Scalar Ω)}
    (hv : ∀ k, Acts dom c Y φ 0 T (F k) (B k) (X k) (Z k)) :
    Response dom p φ 1 T X F B Z := by
  refine Response.unit hY hφ hne hT (fun k => (h.valid k).smooth)
    (fun k => (h.valid k).compact) ?_ hv
  intro k
  simpa only [sub_self] using (h.valid k).support

end SingleControl.ClearanceBridge.Vary.Common
