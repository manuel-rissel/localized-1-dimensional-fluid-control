module
public import SingleControl.EnergyPath

/-!
# Time-dependent Euler forcing

Smoothness and the common compact support imply that the derivative of
the curl is itself an admissible vorticity test, including at both
endpoints. The force can then be sampled at any time for an impulse.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Seed
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {K : Type} [MetricSpace K] [CompactSpace K] {ν h a b s t S T c : ℝ}
  {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {D : Data Ω}
  {Y : Motion Ω} {Z Z' : Curve Ω K}

theorem Path.derivative (hp : Path dom Y S) (hS : 0 < S) (ht : t ∈ Icc 0 S) :
    Y.r t ∈ TestSpace Ω := by
  obtain ⟨g,hg,A,ha,hi,he⟩ := hp.vorticity
  obtain ⟨O,ho,hAo,hsub,hc⟩ := exists_open_between_and_isCompact_closure ha dom.isOpen hi
  obtain ⟨χ,hχ,_,hχO,hχA⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) ho ha.isClosed hAo
  let f := fun t x => χ x * g t x
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := (hχ.comp contDiff_snd).mul hg
  have hs (u : ℝ) : tsupport (f u) ⊆ closure O := by
    rw [← hχO]
    exact tsupport_mul_subset_left
  let P := sample dom hf (fun u => (hs u).trans hsub)
  have hm (u : ℝ) (hu : u ∈ Icc 0 S) : (P.q u).1 = (Y.q u).1 := by
    apply Lp.ext
    refine (sample_ae dom hf _ u).trans (EventuallyEq.trans ?_ (he u hu).2.symm)
    filter_upwards with x
    by_cases hx : x ∈ A
    · exact congrArg (· * g u x) ((hχA x).mp hx) |>.trans (one_mul _)
    · simp [f,image_eq_zero_of_notMem_tsupport (f := g u)
        (x := x) (fun hh => hx ((he u hu).1 hh))]
  have hd : HasDerivWithinAt (fun u => (Y.q u).1) (P.r t) (Icc 0 S) t :=
    (P.deriv t).hasDerivWithinAt.congr (fun u hu => (hm u hu).symm) (hm t ht).symm
  have hu := uniqueDiffOn_Icc hS t ht
  rw [← ((hd.derivWithin hu).symm.trans ((Y.deriv t).hasDerivWithinAt.derivWithin hu))]
  have ht' : tsupport (dt f t) ⊆ closure O := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hn
    have hz (r : ℝ) : f r x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hs r h))
    apply hx
    have hd' := dt_deriv hf t x
    simp_rw [hz] at hd'
    exact hd'.unique (hasDerivAt_const t _)
  exact ⟨_,smooth_slice (smooth_dt hf) t,hc.of_isClosed_subset (isClosed_tsupport _) ht',
    ht'.trans hsub,(sample_dt dom hf _ t).symm⟩

/-- The pointwise force has no obligation to be constant in time. -/
def Along (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω)) (Y : Motion Ω) (s t : ℝ) : Prop :=
  ∀ u ∈ Icc s t, Y.q u ∈ valid dom ∧
    ∃ D ∈ valid dom, state dom D ∈ E ∧ Y.r u = D.1 - selfAdvection (Y.q u)

theorem Path.along (hp : Path dom Y S) (hS : 0 < S) (hf : ∀ t ∈ Icc 0 S, drive dom Y t ∈ E) :
    Along dom E Y 0 S := by
  intro u hu
  have hy := hp.admissible u hu
  obtain ⟨B,hB,h⟩ := valid_advection hy hy
  let q : TestSpace Ω := ⟨Y.r u,hp.derivative hS hu⟩
  let D := pack dom q + B
  have he : D.1 = Y.r u + selfAdvection (Y.q u) := by
    change Y.r u + B.1 = _
    rw [h]; rfl
  refine ⟨hy,D,(valid dom).add_mem (pack_valid dom q) hB,?_,?_⟩
  · rw [state,he]
    exact hf u hu
  · rw [he,add_sub_cancel_right]

theorem Along.mono {s' t' : ℝ} (h : Along dom E Y s t) (hs : s ≤ s') (ht : t' ≤ t) :
    Along dom E Y s' t' := fun u hu => h u (Icc_subset_Icc hs ht hu)

theorem Along.backward (h : Along dom E Y 0 S) : Along dom E (Y.backward S) 0 S := by
  intro u hu
  obtain ⟨hy,D,hD,hE,he⟩ := h _ (reflect_time hu)
  refine ⟨(valid dom).neg_mem hy,D,hD,hE,?_⟩
  change Y.r (S-u) = D.1 - (-(Y.q (S-u)).2.2.1) (-(Y.q (S-u)).1)
  rw [neg_apply,map_neg,neg_neg]
  exact he

end SingleControl.Energy
