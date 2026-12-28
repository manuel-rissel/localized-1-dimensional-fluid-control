module
public import SingleControl.LayerFar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Confining a front by the boundary speed -/
@[expose] public section
namespace SingleControl.Reversal
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ U A : Set Plane} {a d : Plane → ℝ} {Y : Plane → Plane}

theorem near_wall {E : Type} [TopologicalSpace E] {J : Set E} (hJ : IsCompact J)
    (dom : Domain Ω Γ) (hd : Continuous d) (hi : ∀ x ∈ Ω, 0 < d x)
    {V : Set (ℝ × Plane × E)} (ho : IsOpen V)
    (hw : ∀ x ∈ frontier Ω ∩ tsupport a, ∀ j ∈ J, ((0:ℝ),x,j) ∈ V) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ x ∈ Ω ∩ tsupport a, d x ≤ σ →
      ∀ j ∈ J, (σ,x,j) ∈ V := by
  let K := closure Ω ∩ tsupport a
  have hc : IsCompact K := dom.bounded.isCompact_closure.inter_right (isClosed_tsupport _)
  let W := {p : ℝ × Plane × E | p.1 < d p.2.1} ∪ V
  have hW : IsOpen W := (isOpen_lt continuous_fst
    (hd.comp (continuous_fst.comp continuous_snd))).union ho
  have hs : {(0:ℝ)} ×ˢ (K ×ˢ J) ⊆ W := by
    rintro ⟨s,x,j⟩ ⟨hs,⟨h₁,h₂⟩,hj⟩
    change s = 0 at hs
    subst s
    by_cases hx : x ∈ Ω
    · exact Or.inl (hi x hx)
    exact Or.inr (hw x ⟨⟨h₁,fun h => hx (interior_subset h)⟩,h₂⟩ j hj)
  obtain ⟨B,D,hB,_,hb,hD,hc'⟩ :=
    generalized_tube_lemma isCompact_singleton (hc.prod hJ) hW hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.mem_nhds (hb (mem_singleton _)))] with σ hσ
  rintro x ⟨hx,ha⟩ ht j hj
  exact (hc' (show (σ,x,j) ∈ B ×ˢ D from
    ⟨hσ,hD ⟨⟨subset_closure hx,ha⟩,hj⟩⟩)).resolve_left (not_lt.mpr ht)

theorem transverse (dom : Domain Ω Γ) (hd : ContDiff ℝ ∞ d) (hi : ∀ x ∈ Ω, 0 < d x)
    (hy : Continuous Y) (hw : ∀ x ∈ frontier Ω ∩ tsupport a, fderiv ℝ d x (Y x) = 1) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ x ∈ Ω ∩ tsupport a, d x ≤ σ →
      ∀ r ∈ Icc (-2:ℝ) 0, 1/2 < fderiv ℝ d (x + (r*σ) • Y x) (Y x) := by
  let F := fun p : ℝ × Plane × ℝ => p.2.1 + (p.2.2 * p.1) • Y p.2.1
  have hc : Continuous F := by unfold F; fun_prop
  have hg := ((hd.continuous_fderiv (by simp)).comp hc).clm_apply
    (hy.comp (continuous_fst.comp continuous_snd))
  exact near_wall (a := a) (isCompact_Icc (a := (-2:ℝ)) (b := 0))
    dom hd.continuous hi (isOpen_lt (continuous_const (y := 1/2)) hg)
    (by intro x hx j _; simp [F,hw x hx]; norm_num)

end SingleControl.Reversal
