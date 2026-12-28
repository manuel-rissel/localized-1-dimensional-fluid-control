module
public import SingleControl.JointWallCompensation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choosing the word inside a prescribed open set before the physical cut -/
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


variable {E W : Set Plane} {hu : IsOpen W} {hd : Disjoint W (frontier Ω ∩ E)}
  {v : Plane → Plane}


/-- The entire forbidden inlet can be removed from the intermediate
word domain even when the harmonic sources use only a smaller patch. -/
theorem select_word (dom : Domain Ω Γ) (u : Cut.OutwardLift m Y)
    (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hu : IsOpen W) (hi : Ω ⊆ W) (hd : Disjoint W (frontier Ω ∩ E))
    (hs : ∀ L : ℝ, 0 < L → Cut.initial u.flow (closure Ω) L ⊆ W)
    (hf : Hamilton.Allowed Ω v)
    {D : Set (Scalar Ω)} (hc : IsCompact D) (he : 0 < ε) (hδ : 0 < δ) :
    ∃ L, ∃ hL : 0 < L, L < δ ∧
      ∃ w, ∃ hw : Cut.Word u.flow Ω E W L w, ∀ q ∈ D,
        ‖(Cut.cutWord u.flow dom hu hd hL.le hw).operator dom.isOpen q -
          Grid.pull (hf.area dom) q‖ < ε := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  obtain ⟨n,hn,hcut⟩ := ((ht.eventually (gt_mem_nhds hδ)).and
    (Cut.vanishing u.flow dom hf (fun n => (hp n).le) ht hc (half_pos he))).exists
  obtain ⟨w,hw,hword⟩ := Cut.word_limit u.flow dom ho ha hu hi hd hf
    (hp n).le (hs _ (hp n)) hc (half_pos he)
  refine ⟨r n,hp n,hn,w,hw,fun q hq => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hword q hq) (hcut q hq)).trans_eq (add_halves ε))

end SingleControl.JointWall
