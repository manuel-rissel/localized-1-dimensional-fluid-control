module
public import SingleControl.ConeHeatDerivative

/-! # Time derivatives with vanishing initial values -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} {u v : ℝ → E} {D : ℝ → E →L[ℝ] X}

/-- Continuous derivatives through order n with one-sided endpoint
values, vanishing initially at every order through n. -/
def Flat (T : ℝ) : ℕ → (ℝ → E) → Prop
  | 0, f => ContinuousOn f (Icc 0 T) ∧ f 0 = 0
  | n+1, f => (ContinuousOn f (Icc 0 T) ∧ f 0 = 0) ∧
      ∃ g, Flat T n g ∧ ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s

theorem Flat.base (a : Flat T n u) : ContinuousOn u (Icc 0 T) ∧ u 0 = 0 := by
  cases n
  · exact a
  · exact a.1

theorem Flat.lower (a : Flat T (n+1) u) : Flat T n u := by
  induction n generalizing u with
  | zero => exact a.1
  | succ n ih =>
    obtain ⟨h,g,hg,he⟩ := a
    exact ⟨h,g,ih hg,he⟩

theorem Flat.congr (a : Flat T n u) (h : EqOn v u (Icc 0 T)) (hT : 0 < T) : Flat T n v := by
  have hb := And.intro (a.base.1.congr h) ((h (left_mem_Icc.mpr hT.le)).trans a.base.2)
  cases n with
  | zero => exact hb
  | succ n =>
    obtain ⟨_,g,hg,he⟩ := a
    exact ⟨hb,g,hg,fun t ht => (he t ht).congr_of_eventuallyEq
      (Eventually.mono (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T from isOpen_Ioo.mem_nhds ht) fun _ hs =>
        h (Ioo_subset_Icc_self hs))⟩

theorem Flat.add (a : Flat T n u) (b : Flat T n v) : Flat T n (u+v) := by
  induction n generalizing u v with
  | zero => exact ⟨a.1.add b.1,by rw [Pi.add_apply,a.2,b.2,add_zero]⟩
  | succ n ih =>
    obtain ⟨h,g,hg,he⟩ := a
    obtain ⟨h',g',hg',he'⟩ := b
    exact ⟨⟨h.1.add h'.1,by rw [Pi.add_apply,h.2,h'.2,add_zero]⟩,
      _,ih hg hg',fun s hs => (he s hs).add (he' s hs)⟩

theorem Flat.apply (a : Flat T n u) (h : ContDiff ℝ ∞ D) :
    Flat T n (fun s => D s (u s)) := by
  induction n generalizing u D with
  | zero => exact ⟨h.continuous.continuousOn.clm_apply a.base.1,by simp only [a.base.2,map_zero]⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := a.2
    obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp h
    exact ⟨⟨h.continuous.continuousOn.clm_apply a.base.1,by simp only [a.base.2,map_zero]⟩,
      _,(ih a.lower hd').add (ih hg h),
      fun s hs => (hd s).hasDerivAt.clm_apply (he s hs)⟩

theorem Flat.of_smooth (T : ℝ) (hu : ContDiff ℝ ∞ u) (h₀ : u =ᶠ[𝓝 0] 0) :
    ∀ n, Flat T n u := by
  intro n
  induction n generalizing u with
  | zero => exact ⟨hu.continuous.continuousOn,h₀.eq_of_nhds⟩
  | succ n ih =>
    have hg : deriv u =ᶠ[𝓝 0] 0 := h₀.deriv.trans (by simp)
    obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp hu
    exact ⟨⟨hu.continuous.continuousOn,h₀.eq_of_nhds⟩,_,ih hd' hg,
      fun t _ => (hd t).hasDerivAt⟩

omit [NormedSpace ℝ E] in
private theorem eq_of_Ioo (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T)) (he : EqOn u v (Ioo 0 T)) :
    EqOn u v (Icc 0 T) := by
  intro t ht
  have hx : t ∈ closure (Ioo 0 T) := (closure_Ioo hT.ne).symm ▸ ht
  have : NeBot (𝓝[Ioo 0 T] t) := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine tendsto_nhds_unique ((hu t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)) ?_
  exact ((hv t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ h => (he h).symm)

theorem flat_next (hT : 0 < T) (hu : ∀ n, Flat T n u) :
    ∃ g, (∀ n, Flat T n g) ∧ ∀ s ∈ Ioo 0 T, HasDerivAt u (g s) s := by
  obtain ⟨_,g,hg,he⟩ := hu 1
  refine ⟨g,fun n => ?_,he⟩
  obtain ⟨_,f,hf,hf'⟩ := hu (n+1)
  exact hf.congr (eq_of_Ioo hT hg.base.1 hf.base.1
    (fun s hs => (he s hs).unique (hf' s hs))) hT

theorem Flat.interior (a : Flat T n u) : ContDiffOn ℝ n u (Ioo 0 T) := by
  induction n generalizing u with
  | zero => simpa using (a.base.1.mono Ioo_subset_Icc_self)
  | succ n ih =>
    obtain ⟨_,g,hg,he⟩ := a
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht => (he t ht).differentiableAt.differentiableWithinAt,
      by simp,(ih hg).congr (fun t ht => (he t ht).deriv)⟩

theorem flat_infty (hu : ∀ n, Flat T n u) : ContDiffOn ℝ ∞ u (Ioo 0 T) :=
  contDiffOn_infty.mpr fun n => (hu n).interior

end SingleControl.Cone.Passive
