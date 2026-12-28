module
public import SingleControl.FocusInverse

/-! # Simultaneous concentration on a compact set away from the pole -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open Set Metric Filter Complex
open scoped Topology ContDiff ComplexConjugate

theorem Flat.near (b : Flat) :
    ∃ V : Set ℂ, IsOpen V ∧ 1 ∈ V ∧ InjOn b.B V ∧
      ∀ z ∈ V, 0 < z.re ∧ Function.Injective (fderiv ℝ b.B z) := by
  let L := fderiv ℝ b.B 1
  have hi : Function.Injective L.toLinearMap := b.regular
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hd : HasFDerivAt b.B (e : ℂ →L[ℝ] ℂ) 1 :=
    (b.smooth.differentiable (by simp) 1).hasFDerivAt
  let u := b.smooth.contDiffAt.toOpenPartialHomeomorph b.B hd (by simp)
  have hu : (1:ℂ) ∈ u.source :=
    b.smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  let V := {z : ℂ | (fderiv ℝ b.B z).IsInvertible}
  have hv : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (b.smooth.continuous_fderiv (by simp))
  refine ⟨u.source ∩ {z : ℂ | 0 < z.re} ∩ V,
    (u.open_source.inter (isOpen_lt continuous_const continuous_re)).inter hv,
    ⟨⟨hu,by simp⟩,e,rfl⟩,?_,fun z hz => ⟨hz.1.2,hz.2.injective⟩⟩
  exact u.injOn.mono fun _ hz => hz.1.1

variable {a : ℂ} {D V : Set ℂ}

theorem focus_uniform (ha : ‖a‖ = 1) (hd : IsCompact D) (hx : a ∉ D)
    (hv : IsOpen V) (h1 : (1:ℂ) ∈ V) :
    ∃ r ∈ Ioo (0:ℝ) 1, MapsTo (focus a r) D V := by
  let f (p : ℝ × ℂ) := focus a p.1 p.2
  have hs : ({1} : Set ℝ) ×ˢ D ⊆ interior (f ⁻¹' V) := by
    rintro ⟨r,z⟩ ⟨hr,hz⟩
    change r = 1 at hr
    subst r
    have he : conj a * z ≠ 1 := by
      intro h
      have h' := congrArg (a * ·) h
      rw [← mul_assoc,Complex.mul_conj',ha] at h'
      simp only [ofReal_one,one_pow,one_mul,mul_one] at h'
      exact hx (h' ▸ hz)
    have hne : 1-conj a*z ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hval : f (1,z) = 1 := by
      simp only [f,focus,shift,ofReal_one,map_one,one_mul,← neg_div,neg_sub]
      exact div_self hne
    have hc : ContinuousAt f (1,z) := by
      unfold f focus shift
      fun_prop (disch := simpa using hne)
    rw [mem_interior_iff_mem_nhds]
    exact hc (hv.mem_nhds (by rwa [hval]))
  obtain ⟨J,U,hJ,_,hj,hu,hh⟩ := generalized_tube_lemma isCompact_singleton hd isOpen_interior hs
  have hmem : J ∈ 𝓝[<] (1:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds (hj (mem_singleton _)))
  obtain ⟨r,hr,hj'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) hmem).exists
  exact ⟨r,hr,fun z hz => show (r,z) ∈ f ⁻¹' V from interior_subset (@hh (r,z) ⟨hj',hu hz⟩)⟩

end SingleControl.Chart
