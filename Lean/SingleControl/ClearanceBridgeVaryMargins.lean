module
public import SingleControl.ClearanceBridgeVaryCopies

/-! # Uniform free margins, joint smoothness and endpoint realization -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {gate : ℝ → ℝ} {pulse : A → ℝ} {u : C(K,A)}

theorem margin_background (h : Density gate) (hd : 0 < d) (hp : Continuous pulse)
    {r : Margin d} (hr : 0 < r.val) :
    Cone.Background d d (tsupport (padded gate 1 d r))
      (fun i => padded gate (pulse i) d r) := by
  have hc := h.control 1 hd hr
  have he : (fun i => padded gate (pulse i) d r) =
      fun i t => pulse i * padded gate 1 d r t := by
    funext i t
    simp [padded,div_eq_mul_inv,mul_assoc]
  rw [he]
  refine background (fun _ => contDiff_const.mul hc.smooth) hc.compact
    (by simpa only [sub_self] using hc.support) ?_ ?_
  · exact fun i => tsupport_mul_subset_right (f := fun _ => pulse i) (g := padded gate 1 d r)
  intro n
  simp_rw [iteratedDeriv_const_mul_field]
  exact (hp.comp continuous_fst).mul
    ((hc.smooth.continuous_iteratedDeriv n (by simp)).comp continuous_snd)

theorem uniform_shift {B : A → ℝ → ℝ} {J : Set ℝ} (hB : Cone.Background d d J B)
    (ha : 0 ≤ a) : SignalsOn a (a+d) (fun i => delay a (B i)) := by
  have h := Cone.Passive.delay_background ha hB
  refine ⟨fun i => (h.valid i).smooth,⟨_,h.compact,?_,h.common⟩,h.joint⟩
  have hi := hB.inner
  rw [sub_self] at hi
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨lt_add_of_pos_right _ (hi ht).1,add_lt_add_right (hi ht).2 _⟩

variable [CompactSpace A] {B C : A → ℝ → ℝ}
    {g : C(A,Signals c d)} {f : C(K,Drive Ω d)}

omit [T2Space K] in
theorem realized (h : JointWall.Realizes dom Y φ ((recover dom).comp X) f C g B σ ε)
    (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (ha : 0 ≤ a) (hd : 0 < d)
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    (hα : ∀ i, Pulse.primitive (C i) d = pulse i)
    (hc : ∀ i, ∀ t ∈ Icc 0 d, |Pulse.primitive (C i) t| ≤ σ)
    (hZ : ∀ k, Reads dom Y (recover dom (X k)) (f k) (C (u k)) (g (u k)) (Z k)) :
    ∃ W, TakesAt dom c Y φ a (a+d) pulse (σ+σ) u F X W ∧ ∀ k, ‖W k-Z k‖ < ε := by
  obtain ⟨⟨J,hB⟩,h₁,h₂,h₃⟩ := h
  obtain ⟨D,hD,W,hW⟩ := actual_response dom hY hφ hd hB ((recover dom).comp X) f F hf
  have he (i) : Piece 0 d (pulse i) (σ+σ) (B i) := by
    have hb := hB.valid i
    refine ⟨hb.smooth,hb.compact,by simpa only [sub_self] using hb.support,
      (h₁ i).trans (hα i),?_⟩
    intro t ht
    have hh := (abs_add_le _ _).trans (add_le_add (h₂ i t).le (hc i t ht))
    rwa [sub_add_cancel] at hh
  refine ⟨⟨fun k => W (k,u k),W.continuous.comp (continuous_id.prodMk u.continuous)⟩,
    ⟨_,uniform_shift hB ha,fun i => (he i).shift ha hd,fun k => (hW k (u k)).2⟩,?_⟩
  exact fun k => h₃ k (u k) _ (hD (u k)) _ _ (hW k (u k)).1 (hZ k)

end SingleControl.ClearanceBridge.Vary
