module
public import SingleControl.Theorems.CycleAction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform schedules for a continuous finite family of safe trajectories -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}

theorem train_phase [CompactSpace A] [T2Space A] (hY : ProfileLift p Y)
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i x, (i,x) ∈ D → ∀ t ∈ Icc 0 (S i), phase g hY t x ∉ inlet c) :
    Action dom p Y I D (fun i => phase g hY (S i)) := by
  let f := SignedRealization.motion dom p (g.canonical hY)
  have he : EqOn f.Z (Extension.field g.s.ψ) (closure Ω) := by
    intro y hy
    rw [g.field hY hy,Pi.neg_apply,g.agrees hy,Pi.neg_apply,neg_neg]
  exact train_direction (g := f) hY g.permitted g.trace he hD hi
    (continuous_const.mul hs) (fun i => mul_nonneg g.pos (hS i))
    (fun i t ht x hx => phase_clear hY (hS i) (hp i x hx) t ht)

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}

variable [CompactSpace A] [T2Space A] {s : Finset A} {f : s → C(A,ℝ)}
  {L e : A → ℝ}

theorem train_partition (hY : ProfileLift p Y) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F)
    (hn : ∀ j i, 0 ≤ f j i) (hs : ∀ i, ∑ j, f j i = 1)
    (hL : ∀ i, 0 ≤ L i) (he : ∀ i, 0 < e i)
    (hclear : ∀ i x, (i,x) ∈ D → ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      dist z (phase (F i) hY t x) ≤ gronwallBound 0 (L i) (e i) 1 → z ∉ inlet c)
    (h : ∀ i j, 0 < f j i → ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖velocity (F j) x - velocity (F i) y‖ ≤ L i * ‖x-y‖ + e i)
    (P : Finset s) :
    ∃ U : A → Plane → Plane, Action dom p Y I D U ∧ Continuous (advance U) ∧
      ∀ i x, (i,x) ∈ D → U i x ∈ closure Ω ∧
        dist (U i x) (phase (F i) hY (∑ j ∈ P, f j i) x) ≤
          gronwallBound 0 (L i) (e i) (∑ j ∈ P, f j i) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨_,Action.identity dom p Y I D,continuous_id,fun i x hx => ⟨hi i x hx,?_⟩⟩
    simp only [Finset.sum_empty,id_eq,start,dist_self,gronwallBound_x0,le_refl]
  | @insert j P hj ih =>
    obtain ⟨U,hU,hu,hu'⟩ := ih
    have ht (i) : (∑ k ∈ P, f k i) + f j i ≤ 1 := by
      rw [add_comm,← Finset.sum_insert (f := fun k => f k i) hj,← hs i]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => hn k i)
    have hh (i x) (hx : (i,x) ∈ D) :=
      step hY (Finset.sum_nonneg (fun k _ => hn k i)) (hn j i) (ht i)
        (hi i x hx) (hu' i x hx).1 (hp i x hx) (hL i) (he i) (hclear i x hx)
        (h i j) (hu' i x hx).2
    have ha : Action dom p Y I (advance U '' D) (fun i => phase (F j) hY (f j i)) := by
      refine train_phase (g := F j) hY (hc.image hu) ?_ (f j).continuous (hn j) ?_
      · rintro i x ⟨⟨k,y⟩,hy,hh'⟩
        change (k,U k y) = (i,x) at hh'
        cases hh'
        exact (hu' i y hy).1
      rintro i x ⟨⟨k,y⟩,hy,hh'⟩
      change (k,U k y) = (i,x) at hh'
      cases hh'
      exact (hh i y hy).1
    refine ⟨_,hU.comp ha,?_,?_⟩
    · exact continuous_fst.prodMk ((phase_continuous (F j) hY).comp
        (((f j).continuous.comp continuous_fst).prodMk hu.snd))
    intro i x hx
    rw [Finset.sum_insert hj,add_comm]
    exact ⟨phase_valid hY (hu' i x hx).1 (hn j i)
      (fun r hr => (hh i x hx).1 r (Ico_subset_Icc_self hr)),(hh i x hx).2⟩

theorem train_sample (hY : ProfileLift p Y) (hF : Family F) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F) (hδ : 0 < δ) :
    ∃ U : A → Plane → Plane, Action dom p Y I D U ∧
      ∀ i x, (i,x) ∈ D → dist (U i x) (phase (F i) hY 1 x) ≤ δ := by
  obtain ⟨r,hr,hs⟩ := hF.clearance hY hc hi hp
  obtain ⟨s,f,hn,hf,h⟩ := hF.shares (lt_min hr hδ)
  choose L hL e he hbudget hb using h
  have hclear (i x) (hx : (i,x) ∈ D) t (ht : t ∈ Icc (0:ℝ) 1) z
      (hz : dist z (phase (F i) hY t x) ≤ gronwallBound 0 (L i) (e i) 1) : z ∉ inlet c :=
    hs i x hx t ht z (hz.trans_lt (lt_min_iff.mp (hbudget i)).1)
  obtain ⟨U,hU,_,hw⟩ := train_partition hY hc hi hp hn hf hL he hclear hb Finset.univ
  refine ⟨U,hU,?_⟩
  intro i x hx
  have hv := (hw i x hx).2
  rw [hf i] at hv
  exact hv.trans (lt_min_iff.mp (hbudget i)).2.le

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}

variable [CompactSpace A] [T2Space A]

theorem train_single (hY : ProfileLift p Y) (hF : Family F) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F) :
    Action dom p Y I D (fun i => phase (F i) hY 1) ∧
      ContinuousOn (advance (fun i => phase (F i) hY 1)) D := by
  refine ⟨Action.of_approx ?_ ?_ (fun _ => train_sample hY hF hc hi hp),?_⟩
  · exact fun i => (Switched.generator (SignedRealization.motion dom p ((F i).canonical hY))
      le_rfl).area ((F i).duration*1)
  · intro i x hx
    exact ((F i).valid hY (hi i x hx) (mul_nonneg (F i).pos zero_le_one)
      (phase_clear hY zero_le_one (hp i x hx))).2
  have hh := hF.paths hY hi hp
  exact continuous_fst.continuousOn.prodMk (hh.comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun q hq => ⟨right_mem_Icc.mpr zero_le_one,hq⟩))

variable {P : List (A → Leg dom p Y I)}

theorem train_family (hY : ProfileLift p Y) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hf : ∀ F ∈ P, Family F)
    (hs : ∀ i, clear {x | (i,x) ∈ D} (atIndex P i)) :
    ∃ W : A → Plane → Plane, Action dom p Y I D W ∧ ContinuousOn (advance W) D ∧
      ∀ i x, (i,x) ∈ D → W i x = run (atIndex P i) x := by
  induction P generalizing D with
  | nil => exact ⟨_,Action.identity dom p Y I D,continuousOn_id,fun _ _ _ => rfl⟩
  | cons F P ih =>
    have hs' (i x) (hx : (i,x) ∈ D) :=
      (hs i).1 x hx
    have hp : Avoid hY D F := by
      intro i x hx t ht
      exact (F i).clear hY (hi i x hx) (hs' i x hx) _
        ⟨mul_nonneg (F i).pos ht.1,mul_le_of_le_one_right (F i).pos ht.2⟩
    let U := fun i => phase (F i) hY 1
    obtain ⟨hU,hcU⟩ := train_single hY (hf F List.mem_cons_self) hc hi hp
    have he (i x) (hx : (i,x) ∈ D) :
        U i x = (F i).path (F i).duration x := by
      unfold U phase
      rw [mul_one]
      exact ((F i).safe hY (hi i x hx) (hs' i x hx) (right_mem_Icc.mpr (F i).pos)).1
    have hi' : ∀ i x, (i,x) ∈ advance U '' D → x ∈ closure Ω := by
      rintro i x ⟨⟨j,y⟩,hy,hj⟩
      change (j,U j y) = (i,x) at hj
      cases hj
      exact phase_valid hY (hi i y hy) zero_le_one
        (fun t ht => hp i y hy t (Ico_subset_Icc_self ht))
    have hs'' : ∀ i, clear {x | (i,x) ∈ advance U '' D} (atIndex P i) := by
      intro i
      have hv : {x | (i,x) ∈ advance U '' D} =
          (F i).path (F i).duration '' {x | (i,x) ∈ D} := by
        ext x
        constructor
        · rintro ⟨⟨j,y⟩,hy,hj⟩
          change (j,U j y) = (i,x) at hj
          cases hj
          exact ⟨y,hy,(he i y hy).symm⟩
        rintro ⟨y,hy,rfl⟩
        exact ⟨(i,y),hy,Prod.ext rfl (he _ _ hy)⟩
      rw [hv]
      exact (hs i).2
    obtain ⟨W,hW,hcW,hw⟩ := ih (hc.image_of_continuousOn hcU) hi'
      (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hs''
    refine ⟨_,hU.comp hW,hcW.comp hcU (mapsTo_image _ _),?_⟩
    intro i x hx
    change W i (U i x) = run (atIndex P i) ((F i).path (F i).duration x)
    exact (hw i _ (mem_image_of_mem (advance U) hx)).trans
      (congrArg _ (he i x hx))

end

end SingleControl.ClearanceBridge.Vary.Common
