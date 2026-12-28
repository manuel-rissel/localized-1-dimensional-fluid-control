module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Fields
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removing a closed ball in the proof of local spanning

A separating pair for the complement can be extended across a slightly
larger sphere. The sphere is connected and hence lies on one side.
-/
@[expose] public noncomputable section
namespace Planar.Interior
open Set Metric LocalizedBoundary.Spatial
variable {Ω : Set Plane} {x : Plane} {r R : ℝ}

theorem puncture_connected (hc : IsPreconnected Ω)
    (hR : r < R) (hb : closedBall x R ⊆ Ω) : IsPreconnected (Ω \ closedBall x r) := by
  rintro U V hU hV hcov ⟨y,hy,hyU⟩ ⟨z,hz,hzV⟩
  have hy' : r < dist y x := lt_of_not_ge hy.2
  have hz' : r < dist z x := lt_of_not_ge hz.2
  obtain ⟨s,hrs,hs⟩ := exists_between (lt_min hR (lt_min hy' hz'))
  rw [lt_min_iff,lt_min_iff] at hs
  have hS : sphere x s ⊆ Ω \ closedBall x r := by
    intro p hp
    have he : dist p x = s := hp
    exact ⟨hb (mem_closedBall.mpr (he.trans_le hs.1.le)),not_le.mpr (hrs.trans_eq he.symm)⟩
  have hrank : 1 < Module.rank ℝ Plane := by norm_num [Plane, rank_prod']
  have hconn := isPreconnected_sphere hrank x s
  have step (A B : Set Plane) (ha : IsOpen A) (hb' : IsOpen B)
      (cover : Ω \ closedBall x r ⊆ A ∪ B)
      (hsp : sphere x s ⊆ A) (a b : Plane) (h₁ : a ∈ Ω) (h₂ : a ∈ A)
      (h₃ : b ∈ Ω) (h₄ : b ∈ B) (h₅ : s < dist b x) :
      ((Ω \ closedBall x r) ∩ (A ∩ B)).Nonempty := by
    have ho : IsOpen (B \ closedBall x s) := hb'.sdiff isClosed_closedBall
    have hall : Ω ⊆ (A ∪ ball x s) ∪ (B \ closedBall x s) := by
      intro q hq
      rcases lt_trichotomy (dist q x) s with h|h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (hsp h))
      · rcases cover (show q ∈ Ω \ closedBall x r from
          ⟨hq,not_le.mpr (hrs.trans h)⟩) with hl|hr'
        · exact Or.inl (Or.inl hl)
        · exact Or.inr ⟨hr',not_le.mpr h⟩
    obtain ⟨p,hp,hl,hpB,hout⟩ := hc _ _ (ha.union isOpen_ball) ho hall
      ⟨a,h₁,Or.inl h₂⟩ ⟨b,h₃,h₄,not_le.mpr h₅⟩
    exact ⟨p,⟨hp,fun h => hout (closedBall_subset_closedBall hrs.le h)⟩,
      hl.resolve_right (fun h => hout (ball_subset_closedBall h)),hpB⟩
  by_cases h : sphere x s ⊆ U
  · exact step U V hU hV hcov h y z hy.1 hyU hz.1 hzV hs.2.2
  obtain ⟨p,hp,hu⟩ := not_subset.mp h
  have hv := (hcov (hS hp)).resolve_left hu
  by_cases hu' : (sphere x s ∩ U).Nonempty
  · obtain ⟨q,hq,h₁,h₂⟩ := hconn _ _ hU hV (hS.trans hcov) hu' ⟨p,hp,hv⟩
    exact ⟨q,hS hq,h₁,h₂⟩
  have hh : sphere x s ⊆ V :=
    fun q hq => (hcov (hS hq)).resolve_left fun hh => hu' ⟨q,hq,hh⟩
  rw [inter_comm U V]
  exact step V U hV hU (hcov.trans (le_of_eq (union_comm _ _))) hh z y hz.1 hzV hy.1 hyU hs.2.1

end Planar.Interior
