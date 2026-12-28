module
public import SingleControl.CalibrationTrial
public import SingleControl.ConeHeatRestrict
public import SingleControl.MeshTarget
public import SingleControl.JointWallAvailable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compactness of the time profiles and of the data -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall SingleControl.Cone.Rough SingleControl.Mesh Planar.ArcControl
open scoped InnerProductSpace
set_option maxHeartbeats 1100000

variable {Ω Γ : Set Plane} {T η ε : ℝ} {c : Arcs Ω Γ} {dom : Domain Ω Γ}
  {Y : H Ω} {φ ψ : ℝ → ℝ} {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {f : C(K,Reset.Drive Ω T)}
  {A : L → ℝ → ℝ} {G : C(L,Signals c T)}

variable {D : L → ℝ → ℝ} {I J : Set ℝ} {a b s : ℝ}
  {Z : C(K × L,Scalar Ω)}

theorem joint (ha : Cone.Background T T I A) :
    Continuous (fun t : L × ℝ => A t.1 t.2) := by
  simpa using ha.joint 0

theorem quiet (ha : Cone.Background T T I A) (hi : I ⊆ Ioo a b)
    (x : L) {t : ℝ} (hb : b ≤ t) : A x t = 0 := by
  by_contra h
  exact hb.not_gt (hi (ha.common x (subset_tsupport _ h))).2

theorem target_family [CompactSpace K] [CompactSpace L] {p : Densities c}
    (hY : ProfileLift p Y) (ha : Cone.Background T T I A) (hd : Cone.Background T T J D)
    (hi : I ∪ J ⊆ Ioo a b) (hb : 0 ≤ b) (hT : b < T)
    (hg : ∀ y, ∀ᵐ t ∂time T, ⇑(G y t) =ᵐ[Cone.Inlet.ds c]
      fun r => A y t * φ r + D y t * ψ r) (dom : Domain Ω Γ)
    (X : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T)) :
    ∃ Z : C(K × L,Scalar Ω), ∀ k y q,
      Reads dom Y (X k) (f k) (A y) (G y) q ↔ q = Z (k,y) := by
  have ht : Continuous (fun t : (K × L) × ℝ => A t.1.2 t.2) :=
    (joint ha).comp (continuous_fst.snd.prodMk continuous_snd)
  have hw (y) : Idle b (A y) (G y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb) (hg y),
      ae_restrict_mem measurableSet_Icc] with t ht h
    have hz := quiet ha (subset_union_left.trans hi) y h.1
    have hu := quiet hd (subset_union_right.trans hi) y h.1
    refine ⟨hz,Lp.ext ?_⟩
    filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with x hx h₀
    simp only [hx,h₀,hz,hu,zero_mul,add_zero,Pi.zero_apply]
  refine (response dom hY ht (X.comp ⟨Prod.fst,continuous_fst⟩)
    (f.comp ⟨Prod.fst,continuous_fst⟩) (G.comp ⟨Prod.snd,continuous_snd⟩)
    hb hT (fun i : K × L => hw i.2)).elim ?_
  intro Z hz
  refine ⟨Z,fun k y q => ⟨fun h => h.unique (hz (k,y)) hY
    (ha.valid y).smooth.continuous (hb.trans hT.le),?_⟩⟩
  intro h
  rw [h]
  exact hz (k,y)

end SingleControl.Calibration
