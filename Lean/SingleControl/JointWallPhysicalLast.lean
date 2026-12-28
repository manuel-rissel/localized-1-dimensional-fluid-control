module
public import SingleControl.JointWallCut

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint controls realizing the last cut on an arbitrarily short interval -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {u : Cut.OutwardLift m Y} {ℓ δ : ℝ}


/-- The last passage carries exactly the prescribed negative integral.
This conclusion is conditional on compact pulse realization. -/
theorem physical_last (h : Cut.realizes u dom) (hC : ConeRealization dom m Y φ)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ)
    [CompactSpace K] [T2Space K] (hℓ : 0 < ℓ) (ha : 0 ≤ a)
    (hd : 0 < d) (ht : a+d ≤ T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ r ∈ Ioo 0 d, ∃ β, Piece a (a+r) (-ℓ) (ℓ+η) β ∧
      ∃ Z : C(K,Scalar Ω), ∀ k,
        Acts dom c Y φ a (a+r) (F k) β (recover dom (X k)) (Z k) ∧
        ‖Z k-(Cut.last u.flow dom.isOpen ℓ hℓ.le).operator dom.isOpen (X k)‖ < ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hfree⟩ := short_free dom ha hd ht he' X F
  obtain ⟨f,hf⟩ := joint_drive ha hr.1.le (by linarith [hr.2] : a+r ≤ T) F
  let R := (recover dom).comp X
  let p : K → Data Ω r := fun k => (R k,f k)
  have hp : Continuous p := R.continuous.prodMk f.continuous
  obtain ⟨s,hs,hsr,hs'⟩ := (h.finish hY zero_lt_one hℓ hr.1 (isCompact_range hp) he' hr.1).exists
  obtain ⟨δ,hδ,hδ',hα,hcut⟩ := hs'.exists
  obtain ⟨B,⟨J,hB⟩,hz,hp',hb⟩ :=
    hC.negative hφ hr.1 hη he' R f hα (Cut.signal_nonpos hℓ.le hδ _)
  have hβ := negative_piece (hB.valid ()) hℓ hδ hδ'.le (sub_le_self r hs.le) (hz ()) (hp' ())
  obtain ⟨G,hG,Z,hZ⟩ := actual_response dom hY hφ hr.1 hB R f F hf
  refine ⟨r,hr,_,hβ.shift ha hr.1,
    ⟨fun k => Z (k,()),Z.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun k => ⟨(hZ k ()).2,?_⟩⟩
  obtain ⟨q,z,hq,hz',he₁⟩ := cut_reads hℓ hr.1 hcut (p k) (mem_range_self k)
  have he₂ := hb k () _ (hG ()) _ _ (hZ k ()).1 hz'
  let V := Cut.last u.flow dom.isOpen ℓ hℓ.le
  let S := V.operator dom.isOpen
  have he₃ : ‖S q - S (X k)‖ < ε/3 := by
    rw [← map_sub]
    exact (V.norm_act dom.isOpen _).trans_lt (hfree k q (gap_force hq (hf k)))
  have he₄ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add he₂ he₁)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add he₄ he₃).trans_eq (by linarith))

end SingleControl.JointWall
