module
public import SingleControl.UniformReturnMesh

/-! A single threshold for discretizing a possibly time-dependent source
on an arbitrary compact family of prescribed comparison curves. -/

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

def expense (h H₀ s t : ℝ) := (t-s)*(h⁻¹ + rate h H₀)

theorem schedule (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (hh : 0 < h) (h₀ : 0 ≤ H₀) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hB : IsCompact B) (hM : 0 < M) (hj : Matches j N B M) (hn : ∀ i, l ≤ N i)
    (hU : Continuous U)
    (hp : ∀ u ∈ Icc a b, ∀ i, p.q (u,i) = h⁻¹ • P u + U (u,i))
    (hv : ∀ u ∈ Icc a b, ∀ i, p.q (u,i) ∈ valid dom)
    (hg : ∀ u ∈ Icc a b, Dominated dom k H₀ (P u))
    (hu : ∀ u ∈ Icc a b, ∀ i, penalty dom K l h (U (u,i)) < 1)
    (hr : ∀ u ∈ Icc a b, ∃ D : Samples dom w hl L R T, ∀ i,
      ‖h • (drift (N i) (p.q (u,i)) - (p.r (u,i) - D.val.1))‖ < c) :
    Moves (clock dom w hl L R T) B M a b (target dom j p a) (target dom j p b)
      (expense h H₀ a b) (charge h (residualCost dom h c) a b) := by
  have hG : 0 ≤ rate h H₀ := by unfold rate; positivity
  obtain ⟨δ,hδ,hd⟩ := common_step (a := a) (b := b)
    (fun D : Samples dom w hl L R T => Fits dom K l h c p N U D.val)
    (by
      intro s hs
      obtain ⟨D,hD⟩ := hr s hs
      exact ⟨D,fun i => fits_near hU i (hu s hs i) (hD i)⟩)
  refine Moves.subdivide _ _ _ (target dom j p) (e := expense h H₀)
    (c := charge h (residualCost dom h c)) hab hb
    (fun _ => by simp [expense]) (fun _ => by funext q; simp [charge])
    (fun _ _ _ _ _ _ => by unfold expense; ring) ?_ ?_ ?_ hδ ?_
  · intro s hs r hr t ht
    exact charge_add (ha.trans hs.1) hr.1 ht.1 (ht.2.trans hb)
  · intro s _ t ht
    exact mul_nonneg (sub_nonneg.mpr ht.1) (add_nonneg (inv_nonneg.mpr hh.le) hG)
  · exact fun _ _ _ ht => charge_nonneg hh ht.1
  intro s hs t ht hst
  obtain ⟨D,hD⟩ := hd s hs t ht hst
  apply coast_step dom k hl hh hG ⟨ha.trans hs.1,ht.1,ht.2.trans hb⟩
    hB hM hj D.property.1 D.property.2 (fun _ hv' => hv _ (Icc_subset_Icc hs.1 ht.2 hv'))
  · intro d hd' i
    have hsd : s+d ∈ Icc a b :=
      ⟨hs.1.trans (le_add_of_nonneg_right hd'.1),by linarith [hd'.2,ht.2]⟩
    rw [Curve.coast,hp (s+d) hsd,add_sub_assoc]
    exact growth_rate (hg (s+d) hsd) hh hl (hn i) _ (hD d hd' i).1
  exact fun d hd' i => (hD d hd' i).2.le

end Bounded
end SingleControl.UniformReturn
