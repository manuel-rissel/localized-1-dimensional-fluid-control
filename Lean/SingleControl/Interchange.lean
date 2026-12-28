module
public import SingleControl.FailureArea

/-! # A smooth local interchange preserving area -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {ψ : Plane → ℝ}

/-- The maps are represented globally, but only their restrictions to Ω act on the data. -/
inductive Allowed (Ω : Set Plane) : (Plane → Plane) → Prop
  | identity : Allowed Ω id
  | flow {ψ : Plane → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ Ω) (g : Extension.Flow (closure Ω) ψ) (t : ℝ) :
      Allowed Ω (g.Φ t)
  | comp {f g : Plane → Plane} (hf : Allowed Ω f) (hg : Allowed Ω g) : Allowed Ω (f ∘ g)

def motions (Ω : Set Plane) := {f | Allowed Ω f}

theorem wall (dom : Domain Ω Γ) (hs : tsupport ψ ⊆ Ω) :
    ∀ x ∈ frontier Ω, ψ x = 0 := by
  intro x hx
  by_contra he
  have h := hs (subset_closure (show x ∈ Function.support ψ from he))
  exact hx.2 (dom.isOpen.interior_eq.symm ▸ h)

theorem Allowed.area (dom : Domain Ω Γ) {f : Plane → Plane} (h : Allowed Ω f) :
    MeasurePreserving f (volume.restrict Ω) (volume.restrict Ω) := by
  induction h with
  | identity => exact MeasurePreserving.id _
  | flow hd _ hs g t =>
    exact Planar.Interior.Transport.volume_preserving dom g hd (wall dom hs) t
  | comp _ _ h k => exact h.comp k

theorem Allowed.inverse {f : Plane → Plane} (h : Allowed Ω f) :
    ∃ g, Allowed Ω g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  induction h with
  | identity => exact ⟨id,.identity,fun _ => rfl,fun _ => rfl⟩
  | flow hd hc hs g t =>
    exact ⟨g.Φ (-t),.flow hd hc hs g _,
      fun x => by rw [← g.group,neg_add_cancel,g.identity],
      fun x => by rw [← g.group,add_neg_cancel,g.identity]⟩
  | comp _ _ h k =>
    obtain ⟨f,hf,h₁,h₂⟩ := h
    obtain ⟨g,hg,h₃,h₄⟩ := k
    exact ⟨g ∘ f,hg.comp hf,h₁.comp h₃,h₂.comp h₄⟩

theorem fixed (g : Extension.Flow (closure Ω) ψ) {x : Plane} (hx : x ∈ Ω)
    (hz : x ∉ tsupport ψ) (t : ℝ) : g.Φ t x = x := by
  apply stationary
  have he := (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq (𝕜 := ℝ)
  rw [g.agree x (subset_closure hx),Extension.field,he]
  simp

namespace Box
variable (B : Box)
local notation "μ" => volume.restrict Ω

theorem reflect (dom : Domain Ω Γ) (hΩ : B.rect ⊆ Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ motions Ω, MeasurePreserving f μ μ ∧
      ∃ E : Set Plane, MeasurableSet E ∧ (μ).real E < ε ∧
        ∀ x ∉ E, (x ∉ B.rect → f x = x) ∧ (x ∈ B.rect → f x = B.o+B.o-x) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨m,hm,l,hl,ha⟩ := B.band («μ» := μ) he
  have hu : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨ψ,hψ,hc,ht,h⟩ := B.cutoff m hl hu
  obtain ⟨g⟩ := Extension.exists_extension dom.bounded.closure ψ hψ
  let t := B.halfTime (density m)
  have hf := Allowed.flow hψ hc (ht.trans hΩ) g t
  let D := B.rect \ B.power m ⁻¹' Ioo l (1/2)
  have hd : MeasurableSet D :=
    B.measurable_rect.diff (measurableSet_Ioo.preimage (B.power_smooth m).continuous.measurable)
  refine ⟨g.Φ t,hf,hf.area dom,D ∪ Ωᶜ,hd.union dom.isOpen.measurableSet.compl,?_,?_⟩
  · apply (measureReal_union_le _ _).trans_lt
    have he' : (μ).real Ωᶜ = 0 := by
      rw [measureReal_def,Measure.restrict_apply dom.isOpen.measurableSet.compl]
      simp
    rwa [he',add_zero]
  · intro x hx
    have h₁ : x ∈ Ω := not_not.mp fun h' => hx (Or.inr h')
    refine ⟨fun hx' => fixed g h₁ (fun hz => hx' (ht hz)) t,fun hr =>
      B.spin hm hΩ g hψ hl hu h ?_⟩
    exact not_not.mp (fun h' => hx (Or.inl ⟨hr,h'⟩))

end Box
end SingleControl.Hamilton
