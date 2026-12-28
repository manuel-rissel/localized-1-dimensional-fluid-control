module
public import SingleControl.FreeEvolutionUnit
import Planar.Extras.TorusJoint.Topology
import Mathlib.Tactic.Linarith

/-! # Two-time propagation, continuous on the closed triangle -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type} [TopologicalSpace P] {ι : E →L[ℝ] H Ω}

abbrev Parameters (Ω : Set Plane) (E : Type) (l L T : ℝ) :=
  E × Icc l L × Drive Ω T

/-- The first argument of S is the physical terminal time, the second
its starting time. The continuous extension outside the time triangle
has no prescribed values. The weak equation uses elapsed time. -/
structure Evolves (ι : E →L[ℝ] H Ω) (l L T : ℝ)
    (S : ℝ → ℝ → Parameters Ω E l L T → E) : Prop where
  initial : ∀ s ∈ Icc 0 T, ∀ p, S s s p = p.1
  flow : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ p : Parameters Ω E l L T,
    ∀ F : ℝ → H Ω, ⇑p.2.2 =ᵐ[volume.restrict (Icc (0:ℝ) T)] F →
    ∃ a : EnergyVelocity Ω p.2.1.val (t-s) (ι p.1) (fun r => F (s+r)),
      ∀ r ∈ Icc 0 (t-s), ι (S (s+r) s p) = a.U r
  continuous : Continuous (fun z : ℝ × ℝ × Parameters Ω E l L T => S z.2.1 z.1 z.2.2)

theorem UnitMap.evolution (h : UnitMap ι (L*T)) (hi : Function.Injective ι)
    (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L) :
    ∃ S, Evolves ι l L T S := by
  let A := Parameters Ω E l L T
  obtain ⟨U,hU⟩ := h.family (P := ℝ × A) hT hl hL
    (continuous_subtype_val.comp continuous_snd.snd.fst) (fun p => p.2.2.1.property)
    (continuous_fst.max (continuous_const (y := 0))) (fun _ => le_max_right _ _)
    continuous_snd.fst continuous_snd.snd.snd
  let S := fun t s (p : A) => U (t-s,s,p)
  refine ⟨S,?_,?_,U.continuous.comp ((continuous_snd.fst.sub continuous_fst).prodMk
    (continuous_fst.prodMk continuous_snd.snd))⟩
  · intro s hs p
    obtain ⟨a,ha⟩ := hU (s,p) 0 le_rfl (by dsimp; rw [max_eq_left hs.1,add_zero]; exact hs.2)
      p.2.2 EventuallyEq.rfl
    apply hi
    unfold S
    rw [sub_self,ha _ ⟨le_rfl,le_rfl⟩,a.initial]
  · intro s t hs hst ht p F hF
    have h := hU (s,p) (t-s) (sub_nonneg.mpr hst)
      (by dsimp; rw [max_eq_left hs]; linarith) F hF
    dsimp only at h
    rw [max_eq_left hs] at h
    obtain ⟨a,ha⟩ := h
    refine ⟨a,fun r hr => ?_⟩
    unfold S
    rw [add_sub_cancel_left]
    exact ha r hr

def Diagonal (S : ℝ → ℝ → Parameters Ω E l L T → E) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ B : Set (Drive Ω T), IsCompact B →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s < δ →
        ∀ x ∈ K, ∀ ν : Icc l L, ∀ f ∈ B, ‖S t s (x,ν,f) - x‖ < ε

theorem Evolves.diagonal {S : ℝ → ℝ → Parameters Ω E l L T → E}
    (h : Evolves ι l L T S) : Diagonal S := by
  intro K hK B hB ε hε
  let W := fun t s (p : Parameters Ω E l L T) => (S t s p,p.2)
  have hi : ∀ s ∈ Icc 0 T, ∀ p, W s s p = p :=
    fun s hs p => Prod.ext (h.initial s hs p) rfl
  have hc : Continuous (fun z : ℝ × ℝ × Parameters Ω E l L T => W z.2.1 z.1 z.2.2) :=
    h.continuous.prodMk continuous_snd.snd.snd
  obtain ⟨δ,hδ,hu⟩ := Planar.Extras.TorusJoint.compact_diagonal hi hc.continuousOn _
    (hK.prod (isCompact_univ.prod hB)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t hs hst ht hd x hx ν f hf
  have hu' := hu s t hs hst ht hd (x,ν,f) ⟨hx,mem_univ _,hf⟩
  rw [Prod.dist_eq] at hu'
  rw [← dist_eq_norm]
  exact (max_lt_iff.mp hu').1

end SingleControl.FreeEvolution
