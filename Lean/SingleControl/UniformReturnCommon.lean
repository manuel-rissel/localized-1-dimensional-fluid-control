module
public import SingleControl.UniformReturnMoves

/-! Compactness chooses one valid mesh size for all comparison labels. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set Filter
open scoped Topology

variable {J : Type} [TopologicalSpace J] [CompactSpace J]
  {I : Type} {a b : ℝ}

theorem common_step (P : I → ℝ → ℝ → J → Prop)
    (h : ∀ s ∈ Icc a b, ∃ i, ∀ j, ∀ᶠ z : (ℝ × ℝ) × J in 𝓝 ((s,0),j),
      P i z.1.1 z.1.2 z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc a b, ∀ t ∈ Ioc s b, t-s < δ →
      ∃ i, ∀ d ∈ Icc 0 (t-s), ∀ j, P i (s+d) d j := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ s ∈ Icc a b,
      ∃ i, ∀ y ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set J), P i (s+r*y.1) (r*y.1) y.2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    obtain ⟨i,hi⟩ := h s hs
    apply Eventually.mono ((isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
      (P := fun z : ℝ × ℝ => fun y : ℝ × J => P i (z.2+z.1*y.1) (z.1*y.1) y.2) ?_)
      (fun _ hz => ⟨i,hz⟩)
    intro y _
    let f := fun z : (ℝ × ℝ) × ℝ × J =>
      ((z.1.2 + z.1.1*z.2.1,z.1.1*z.2.1),z.2.2)
    have hf : Continuous f := by unfold f; fun_prop
    have ht : Tendsto f (𝓝 ((0,s),y)) (𝓝 ((s,0),y.2)) := by
      simpa [f] using hf.tendsto ((0,s),y)
    exact ht.eventually (hi y.2)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,fun s hs t ht hst => ?_⟩
  have hr := sub_pos.mpr ht.1
  obtain ⟨i,hi⟩ := hd (y := t-s) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hr]) s hs
  refine ⟨i,fun d hD j => ?_⟩
  have hp : d / (t-s) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hD.1 hr.le,(div_le_one hr).mpr hD.2⟩
  simpa only [mul_div_cancel₀ _ hr.ne'] using hi (d/(t-s),j) ⟨hp,mem_univ _⟩

end SingleControl.UniformReturn
