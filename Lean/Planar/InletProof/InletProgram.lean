module

public import Planar.InletProof.Signal
public import Planar.InletProof.GoodFamilies

/-! # A single smooth signal for all regular members of an affine family -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable [pair : GatePair] {c : Chart Ω Γ} {S : ℝ}

theorem pullback_support (dom : Domain Ω Γ) (flow : SteadyFlow c)
    (ht : ∀ u ∈ flow.region, u.1 < S) (w : TestSpace Ω)
    (hs : tsupport (representative Ω w) ⊆ accessible flow) :
    tsupport (Transit.inflow S Ω (Ioo 1 2) flow.Φ c.ξ (representative Ω w)) ⊆ patch S := by
  let Z := Transit.entrance flow.Φ c.ξ
  let D := flow.region
  let F := Function.invFunOn Z D
  let W := representative Ω w
  obtain ⟨ho,hb,_⟩ := flow.coordinates dom.isOpen dom.bounded.isCompact_closure dom.nonempty
  have hi : ContinuousOn F Ω :=
    (Transit.smooth_inverse ho hb flow.smooth flow.nonsingular).continuousOn
  have hr := representative_spec dom.isOpen w
  have hk : IsCompact ((Transit.reverseTime S ∘ F) '' tsupport W) :=
    IsCompact.image_of_continuousOn hr.2.1
      ((Transit.smooth_reverseTime S).continuous.comp_continuousOn (hi.mono hr.2.2.1))
  refine (closure_minimal ?_ hk.isClosed).trans ?_
  · intro u hu
    let p := Transit.reverseTime S u
    change D.indicator (W ∘ Z) p ≠ 0 at hu
    have hp : p ∈ D := by_contra fun hn => hu (indicator_of_notMem hn _)
    rw [indicator_of_mem hp] at hu
    exact ⟨Z p,subset_tsupport W hu,congrArg (Transit.reverseTime S)
      (hb.injOn.leftInvOn_invFunOn hp) |>.trans (Transit.reverseTime_reverseTime S u)⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hf : F x ∈ D := hb.surjOn.mapsTo_invFunOn (hs hx).1
    exact ⟨⟨sub_pos.mpr (ht _ hf),sub_lt_self _ hf.1⟩,(hs hx).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem good_program_at (dom : Domain Ω Γ) (flow : SteadyFlow c) (h : Saturating)
    (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω)
    (hs : ∀ p, tsupport (representative Ω (s + R p)) ⊆ accessible flow)
    {S : ℝ} (ht : ∀ u ∈ flow.region, u.1 < S) :
    ∃ a : E →ᵃ[ℝ] (Plane → ℝ), InflowProgram flow S s R a := by
  obtain ⟨ho,hb,_⟩ := flow.coordinates dom.isOpen dom.bounded.isCompact_closure dom.nonempty
  let f := desired flow S s R
  let B := (convertLabels c S).toAffineMap.comp f
  have hs' (p : E) : tsupport (f p) ⊆ patch S := pullback_support dom flow ht _ (hs p)
  have hB (p : E) : ContDiff ℝ ∞ (B p) ∧ tsupport (B p) ⊆ Ioo 0 S ×ˢ Ioo 1 2 := by
    obtain ⟨hw,hc,hsub,_⟩ := representative_spec dom.isOpen (s + R p)
    obtain ⟨h₁,h₂,_⟩ := Transit.smooth_inflow ho hb flow.smooth flow.nonsingular ht hw hc hsub
    exact converted c S h (f p) h₁ h₂ (hs' p)
  have h1 : ∀ y ∈ Ioo (1:ℝ) 2, 0 < (fun _ => (1:ℝ)) y := fun _ _ => zero_lt_one
  have hsm := fun p => (hB p).1
  have hsub := fun p => (hB p).2
  obtain ⟨a,ha⟩ := pulseSignal_family_affine contDiff_const h1 B hsm hsub
  refine ⟨a,ht,?_,?_,?_,?_,?_⟩
  · intro p x hx
    exact Transit.terminal_value hb ht (representative Ω (s + R p)) hx
  · intro p
    rw [ha]
    exact pulseSignal_smooth contDiff_const h1 (hsm p) (hsub p)
  · simp_rw [ha]
    exact pulseSignal_joint_smooth contDiff_const h1 B hsm hsub
  · intro p
    rw [ha]
    exact pulseSignal_localized _ (hsub p)
  · intro p t y hy
    have hh := pulseSignal_integral contDiff_const h1 (hsm p) (hsub p) t (GatePair.ratio_mem _ hy)
    simp only [one_pow,one_mul,mul_one] at hh
    rw [ha,GatePair.cut,hh,mul_left_comm]
    exact congrArg (inletThreshold (GatePair.ratio y) * ·) (read_signal c S h _ (hs' p) t y hy)

theorem good_program (dom : Domain Ω Γ) (flow : SteadyFlow c) (h : Saturating)
    (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω)
    (hs : ∀ p, tsupport (representative Ω (s + R p)) ⊆ accessible flow) :
    ∃ S : ℝ, 0 < S ∧ ∃ a : E →ᵃ[ℝ] (Plane → ℝ), InflowProgram flow S s R a := by
  obtain ⟨_,_,S,hS,ht⟩ := flow.coordinates dom.isOpen dom.bounded.isCompact_closure dom.nonempty
  exact ⟨S,hS,good_program_at dom flow h s R hs ht⟩

end Planar.InletProof
