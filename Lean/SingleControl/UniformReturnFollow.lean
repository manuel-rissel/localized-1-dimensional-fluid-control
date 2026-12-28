module
public import SingleControl.UniformReturnAlign

/-! Follow the two halves through the insertion and discharge the
approximation by a single family of physical commands. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}
variable {f g u₀ : Family Ω l L R T} {r : ℝ}
variable {V W : Solenoidal Ω} {η : ℝ}

omit [CompactSpace J] in
theorem Aligned.middle (he : Aligned dom j B M s S η Z Z' V W)
    (h : ℝ) (Y : Motion Ω) (α : ℝ) (hα : |α| ≤ M)
    (q : Parameters Ω l L R T) (x : Solenoidal Ω) (hx : x ∈ B) :
    dist (high dom j Y Z h s α q x + α • V) (high dom j Y Z' h s α q x) ≤ η := by
  rw [high,high,add_right_comm,dist_add_right]
  exact (he α hα q x hx).2.1

omit [CompactSpace J] in
theorem follow_pair (hB : IsCompact B) (hM : 0 < M)
    (he : Aligned dom j B M s S η Z Z' V W)
    (hv : V ∈ translations dom w hl L R T)
    (h₀ : 0 ≤ H₀) (hh : 0 < h) (hη : 0 < η)
    (hc : 2*h*R^2 + 4*S*(‖curlVelocity dom‖*c)^2 < η^2)
    (hε : (gain S H₀ * (3*gain S H₀+2)+2) * η < ε)
    {d : ℝ} (ha : Window T a d) (hb : b ≤ T) (ht : b-d ≤ 2*S*h) (hr : r ∈ Icc d b)
    (hs : ∀ q : Parameters Ω l L R T, ∀ x ∈ B, dist (idle dom hl a d q x) x < η)
    (p : Ride dom w hl B M h H₀ c d r (target dom j Z S) (high dom j Y Z h s))
    (p' : Ride dom w hl B M h H₀ c r b (high dom j Y Z' h s) (target dom j Z' S)) :
    ∃ f ∈ reach w l L R T a b, Near B M ε f (fun α _ x => x + α • W) := by
  let P := clock dom w hl L R T
  have ha' : Window T a r := ⟨ha.1,ha.2.1.trans_le hr.1,hr.2.trans hb⟩
  have hG := gain_pos S H₀
  obtain ⟨g,hg,hg'⟩ := p.follow h₀ hh hr.1 (hr.2.trans hb)
    ((sub_le_sub_right hr.2 d).trans ht) hη hc ha
      (covered_of_mem (P := P) (P.free ha))
  have hj := hg.jump ha' hB hM hv (ContinuousMap.id ℝ)
  obtain ⟨f,hf,hf'⟩ := p'.follow h₀ hh hr.2 hb ((sub_le_sub_left hr.1 b).trans ht) hη hc ha' hj
  obtain ⟨u,hu,hu'⟩ := hf η hη
  refine ⟨u,hu,fun α hα q x hx => ?_⟩
  obtain ⟨h₁,_,h₃⟩ := he α hα q x hx
  have h₂ := he.middle h Y α hα q x hx
  have hg₀ := (dist_triangle _ x _).trans (add_le_add (hs q x hx).le h₁)
  have hg₁ := (hg' α hα q x hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add hg₀ le_rfl) hG.le)
  have hj' := (dist_triangle _ (high dom j Y Z h s α q x + α • V) _).trans
    (add_le_add (show dist (g α q x + α • V)
      (high dom j Y Z h s α q x + α • V) ≤ gain S H₀ * (η+η+η) by rw [dist_add_right]; exact hg₁) h₂)
  have hf₁ := (hf' α hα q x hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add hj' le_rfl) hG.le)
  have hf₂ := (dist_triangle _ (target dom j Z' S α q x) _).trans (add_le_add hf₁ h₃)
  have hm := (dist_triangle _ (f α q x) _).trans (add_le_add (hu' α hα q x hx).le hf₂)
  exact hm.trans_lt (by linarith only [hε])

end Bounded
end SingleControl.UniformReturn
