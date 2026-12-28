module

public import Boundary.TorsionBarrier
public import Boundary.WallDistance
public import Boundary.Torsion

/-!
# Linear growth of a potential generated in a boundary layer

Enlarge the width and both bounds on the source by the same positive
amount. The barrier then gives strict comparison for both signs of the
potential. Passing to the limit also covers a layer of width zero.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set Filter
open scoped ContDiff Topology

variable {Ω Γ : Set Plane}

private theorem strict_compare (dom : Domain Ω Γ) {g u : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x ∈ frontier Ω, g x = 0)
    (hu : ContDiff ℝ ∞ u) (hu₀ : ∀ x ∈ frontier Ω, u x = 0)
    (h : ∀ x ∈ Ω, planarLap g x < -|planarLap u x|) :
    ∀ x ∈ Ω, |u x| ≤ g x := by
  have compare {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v)
      (hv₀ : ∀ x ∈ frontier Ω, v x = 0)
      (hl : ∀ x ∈ Ω, planarLap g x < planarLap v x) : ∀ x ∈ Ω, v x ≤ g x := by
    have hm : ∀ x ∈ Ω, 0 < (g - v) x := by
      apply strict_min dom.isOpen dom.bounded (u := g - v) (hg.sub hv)
      · intro x hx
        simp [hg₀ x hx,hv₀ x hx]
      · intro x hx
        rw [lap_difference hg hv,sub_neg]
        exact hl x hx
    exact fun x hx => sub_nonneg.mp (hm x hx).le
  have h₁ := compare hu hu₀ (fun y hy => (h y hy).trans_le (neg_le.mp (neg_le_abs _)))
  have hz : ContDiff ℝ ∞ (0 : Plane → ℝ) := contDiff_const
  have h₂ : ∀ x ∈ Ω, (0 - u) x ≤ g x := by
    apply compare (v := 0 - u) (hz.sub hu)
    · intro x hx
      simp [hu₀ x hx]
    · intro x hx
      rw [lap_difference hz hu,show planarLap 0 x = 0 by simp [planarLap],zero_sub]
      exact (h x hx).trans_le (neg_le_neg (le_abs_self _))
  intro x hx
  exact abs_le'.mpr ⟨h₁ x hx,by simpa using h₂ x hx⟩

/-- The linear growth bound depends only on the domain. -/
theorem Domain.layer_potential (dom : Domain Ω Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 ≤ q → 0 ≤ B → 0 ≤ ε →
      ∀ u : Plane → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, |planarLap u x| ≤ B) →
        (∀ x ∈ Ω, q < wallDist Ω x → |planarLap u x| ≤ ε) →
        ∀ x ∈ Ω, |u x| ≤ C * (B*q+ε) * wallDist Ω x := by
  obtain ⟨w,hw,hw₀,hl,hp,hn⟩ := dom.torsion
  obtain ⟨L,c,hL,hc,ht⟩ := dom.wall_coercive hw hw₀ hp hn
  obtain ⟨C,hC,hbar⟩ := torsion_barrier hw hw₀ hl hL hc ht
  refine ⟨C,hC,?_⟩
  intro q B ε hq hB hε u hu hu₀ hbound hfar x hx
  let F (s : ℝ) := C * ((B+s)*(q+s)+(ε+s)) * wallDist Ω x
  have hF : Continuous F := by unfold F; fun_prop
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (C * (B*q+ε) * wallDist Ω x)) := by
    simpa only [F,add_zero] using (hF.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : 0 < s := hs
  obtain ⟨g,hg,hg₀,hg'⟩ := hbar (q+s) (B+s) (ε+s) (add_pos_of_nonneg_of_pos hq hs₀)
    (add_nonneg hB hs₀.le) (add_nonneg hε hs₀.le)
  refine le_trans (strict_compare dom hg hg₀ hu hu₀ ?_ x hx) (hg' x hx).1
  intro y hy
  obtain ⟨_,he,hb⟩ := hg' y hy
  rcases le_or_gt (wallDist Ω y) (q+s) with hnear | hout
  · exact (hb hnear).trans_lt (neg_lt_neg ((hbound y hy).trans_lt (lt_add_of_pos_right B hs₀)))
  · have hdist := (lt_add_of_pos_right q hs₀).trans hout
    exact he.trans_lt (neg_lt_neg ((hfar y hy hdist).trans_lt (lt_add_of_pos_right ε hs₀)))

end LocalizedBoundary
