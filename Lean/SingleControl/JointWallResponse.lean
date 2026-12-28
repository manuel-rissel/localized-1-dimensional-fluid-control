module
public import SingleControl.JointWallRead

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong response maps on compact parameter families -/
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


/-- Terminal vorticity of the variational solution. Both the
background amplitude and the effective arclength trace are explicit. -/
def Reads (dom : Domain Ω Γ) (Y : H Ω) (x : Solenoidal Ω) (f : Drive Ω d)
    (α : ℝ → ℝ) (g : Signals c d) (q : Scalar Ω) : Prop :=
  ∃ C, ∃ l : VelocityInterpolation Ω C, ∃ v U,
    Solution l 1 x.val (fun t => α t • Y) f (wallSignal dom c d g) v U ∧
    U d = (recover dom q).val

theorem Reads.determines (h : Reads dom Y x f α g q)
    (hY : ProfileLift m Y) (hc : Continuous α) (hd : 0 ≤ d) {v : V Ω d}
    (hv : Solution l 1 x.val (fun t => α t • Y) f (wallSignal dom c d g) v U) :
    U d = (recover dom q).val := by
  obtain ⟨_,_,_,_,hu,he⟩ := h
  obtain ⟨B,hB,hb⟩ := hY.velocity dom hc d
  exact ((hv.unique (switch hu l) dom zero_lt_one hb hB).1 (right_mem_Icc.mpr hd)).trans he

theorem Reads.unique (h : Reads dom Y x f α g q) (h' : Reads dom Y x f α g z)
    (hY : ProfileLift m Y) (hc : Continuous α) (hd : 0 ≤ d) : q = z := by
  obtain ⟨_,_,_,_,hu,he⟩ := h
  exact (reconstruction dom.curl_bijective).injective
    (val_injective dom.isOpen (he.symm.trans (h'.determines hY hc hd hu)))

theorem response (dom : Domain Ω Γ) (hY : ProfileLift m Y) [CompactSpace K]
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2))
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) (G : C(K,Signals c d))
    (hb : 0 ≤ b) (hbd : b < d) (hi : ∀ k, Idle b (A k) (G k)) :
    ∃ Z : C(K,Scalar Ω), ∀ k, Reads dom Y (X k) (f k) (A k) (G k) (Z k) := by
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨B,hB,hy,_⟩ := harmonic_family dom hY hA d
  choose v W hw using fun k => solve dom zero_lt_one (hb.trans_lt hbd)
    l (X k).property (hy k) hB (f k) (wallSignal_trace dom (G k))
  let U (k) : Solenoidal Ω := ⟨W k b,tangent (hw k) ⟨hb,hbd.le⟩⟩
  have hc : Continuous U :=
    (weak_continuous dom hY hA X f G hw ⟨hb,hbd.le⟩).subtype_mk _
  obtain ⟨S,hS⟩ := shifted_continuous dom zero_lt_one (sub_pos.mpr hbd) hb le_rfl
    (show b + (0+(d-b)) ≤ d by rw [zero_add,add_sub_cancel])
  refine ⟨⟨fun k => S (U k,f k),S.continuous.comp (hc.prodMk f.continuous)⟩,?_⟩
  intro k
  have hq := hS (U k,f k)
  simp only [zero_add] at hq
  exact ⟨M,l,v k,W k,hw k,read_tail (hw k) hb hbd (hi k) (x := U k) rfl hq⟩

end SingleControl.JointWall
