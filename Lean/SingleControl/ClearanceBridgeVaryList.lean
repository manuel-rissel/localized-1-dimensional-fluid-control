module
public import SingleControl.ClearanceBridgeVaryFinite

/-! # Any fixed number of continuously varying fields and durations -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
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

theorem Family.single (hY : ProfileLift p Y) (hF : Family F) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F) :
    Act dom p Y I D (fun i => phase (F i) hY 1) ∧
      ContinuousOn (advance (fun i => phase (F i) hY 1)) D := by
  refine ⟨Act.of_approx ?_ ?_ (fun _ => hF.approximate hY hc hi hp),?_⟩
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

def atIndex (P : List (A → Leg dom p Y I)) (i : A) := P.map (fun F => F i)

theorem family_list (hY : ProfileLift p Y) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hf : ∀ F ∈ P, Family F)
    (hs : ∀ i, clear {x | (i,x) ∈ D} (atIndex P i)) :
    ∃ W : A → Plane → Plane, Act dom p Y I D W ∧ ContinuousOn (advance W) D ∧
      ∀ i x, (i,x) ∈ D → W i x = run (atIndex P i) x := by
  induction P generalizing D with
  | nil => exact ⟨_,Act.identity dom p Y I D,continuousOn_id,fun _ _ _ => rfl⟩
  | cons F P ih =>
    have hs' (i x) (hx : (i,x) ∈ D) :=
      (hs i).1 x hx
    have hp : Avoid hY D F := by
      intro i x hx t ht
      exact (F i).clear hY (hi i x hx) (hs' i x hx) _
        ⟨mul_nonneg (F i).pos ht.1,mul_le_of_le_one_right (F i).pos ht.2⟩
    let U := fun i => phase (F i) hY 1
    obtain ⟨hU,hcU⟩ := (hf F List.mem_cons_self).single hY hc hi hp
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

end SingleControl.ClearanceBridge.Vary
