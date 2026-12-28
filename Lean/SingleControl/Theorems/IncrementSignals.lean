module
public import SingleControl.Theorems.IncrementFamily
public import SingleControl.UniformReturnCommands

/-! # Smooth controls for a whole finite run -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

variable {X R J : Type} [NormedAddCommGroup X] [TopologicalSpace J]
  {T a b c ε : ℝ} {P : Clock X R T} {K : Set X}


open Planar.Approximation
variable {ι : Type} {u v : J → ι → ℝ → ℝ} {g : Response J X R}

def Controls (a b : ℝ) (u : J → ι → ℝ → ℝ) : Prop :=
  ∃ s t, a < s ∧ s < t ∧ t < b ∧ Signals s t u

theorem Controls.comp {w : ℝ → ι → ℝ → ℝ} (hw : Commands a b w) (A : C(J,ℝ)) :
    Controls a b (fun j => w (A j)) := by
  obtain ⟨s,t,hs,hst,ht,h⟩ := hw
  refine ⟨s,t,hs,hst,ht,fun j => h.smooth _,fun j => h.support _,fun i n => ?_⟩
  exact (h.joint i n).comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)

theorem Controls.at_point (hu : Controls a b u) (j : J) :
    Commands a b (fun _ => u j) := by
  obtain ⟨s,t,hs,hst,ht,h⟩ := hu
  refine ⟨s,t,hs,hst,ht,fun _ => h.smooth j,fun _ => h.support j,fun i n => ?_⟩
  exact (h.joint i n).comp (continuous_const.prodMk continuous_snd)

theorem Controls.merge (hu : Controls a b u) (hv : Controls b c v) :
    Controls a c (u+v) := by
  obtain ⟨s,t,hs,hst,ht,h⟩ := hu
  obtain ⟨d,r,hd,hdr,hr,h'⟩ := hv
  have htd := ht.trans hd
  refine ⟨s,r,hs,hst.trans (htd.trans hdr),hr,fun α i => (h.smooth α i).add (h'.smooth α i),
    fun α i => (tsupport_add _ _).trans (union_subset
      ((h.support α i).trans (Icc_subset_Icc_right (htd.trans hdr).le))
      ((h'.support α i).trans (Icc_subset_Icc_left (hst.trans htd).le))),fun i n => ?_⟩
  apply ((h.joint i n).add (h'.joint i n)).congr
  intro z
  exact (iteratedDeriv_add (n := n) ((h.smooth z.1 i).of_le (by simp)).contDiffAt
    ((h'.smooth z.1 i).of_le (by simp)).contDiffAt).symm

/-- These two properties of actual solutions will be checked for each geometry. -/
structure Implements (P : Clock X R T)
    (E : ℝ → ℝ → (ι → ℝ → ℝ) → R → X → X → Prop) : Prop where
  one : ∀ {a b} {f : Sheet X R}, f ∈ P.reach a b →
    ∃ w, Commands a b w ∧ ∀ α q x, E a b (w α) q x (f α q x)
  merge : ∀ {a b c} {u v : ι → ℝ → ℝ} {q : R} {x y z : X},
    Window T a b → Window T b c →
    Commands a b (fun _ => u) → Commands b c (fun _ => v) →
    E a b u q x y → E b c v q y z → E a c (u + v) q x z

variable {E : ℝ → ℝ → (ι → ℝ → ℝ) → R → X → X → Prop}

theorem Run.signals (h : Run P a b g) (hp : Implements P E) :
    ∃ u, Controls a b u ∧ ∀ j q x, E a b (u j) q x (g j q x) := by
  induction h with
  | one _ hf A =>
    obtain ⟨w,hw,he⟩ := hp.one hf
    exact ⟨_,Controls.comp hw A,fun j => he (A j)⟩
  | step h hbc hf A ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨w,hw,hf⟩ := hp.one hf
    have hv := Controls.comp hw A
    exact ⟨_,hu.merge hv,fun j q x => hp.merge h.window hbc
      (hu.at_point j) (hv.at_point j) (he j q x) (hf _ q _)⟩

theorem Schedule.signals [NormedSpace ℝ X] [CompactSpace J] (h : Schedule P a b g)
    (hp : Implements P E) (hK : IsCompact K) (he : 0 < ε) :
    ∃ u, Controls a b u ∧ ∀ j q, ∀ x ∈ K, ∃ y,
      E a b (u j) q x y ∧ dist y (g j q x) < ε := by
  obtain ⟨v,hv,hclose⟩ := h.attain hK ε he
  obtain ⟨u,hu,hf⟩ := hv.signals hp
  exact ⟨_,hu,fun j q x hx => ⟨_,hf j q x,hclose j q x hx⟩⟩

end SingleControl.Theorems.Increments
