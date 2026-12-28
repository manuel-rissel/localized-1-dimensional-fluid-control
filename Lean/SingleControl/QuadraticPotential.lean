module

public import SingleControl.QuadraticBarrier
public import Boundary.WallDistance
public import Boundary.Torsion

/-! # Global quadratic potential comparison -/
@[expose] public section
namespace SingleControl.Reversal
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ : Set Plane}

theorem strict_compare (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {g u : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hu : ContDiff ℝ ∞ u) (hbdy : ∀ x ∈ frontier Ω, |u x| ≤ g x)
    (h : ∀ x ∈ Ω, planarLap g x < -|planarLap u x|) :
    ∀ x ∈ Ω, |u x| ≤ g x := by
  have compare {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v)
      (hv₀ : ∀ x ∈ frontier Ω, v x ≤ g x)
      (hl : ∀ x ∈ Ω, planarLap g x < planarLap v x) : ∀ x ∈ Ω, v x ≤ g x := by
    have hm : ∀ x ∈ Ω, 0 < (g - v) x := by
      apply strict_min ho hb (u := g - v) (hg.sub hv)
      · intro x hx
        exact sub_nonneg.mpr (hv₀ x hx)
      · intro x hx
        rw [lap_difference hg hv,sub_neg]
        exact hl x hx
    exact fun x hx => sub_nonneg.mp (hm x hx).le
  have h₁ := compare hu (fun y hy => (le_abs_self _).trans (hbdy y hy)) (fun y hy => (h y hy).trans_le (neg_le.mp (neg_le_abs _)))
  have hz : ContDiff ℝ ∞ (0 : Plane → ℝ) := contDiff_const
  have h₂ : ∀ x ∈ Ω, (0 - u) x ≤ g x := by
    apply compare (v := 0 - u) (hz.sub hu)
    · intro x hx
      simpa using (neg_le_abs _).trans (hbdy x hx)
    · intro x hx
      rw [lap_difference hz hu,show planarLap 0 x = 0 by simp [planarLap],zero_sub]
      exact (h x hx).trans_le (neg_le_neg (le_abs_self _))
  intro x hx
  exact abs_le'.mpr ⟨h₁ x hx,by simpa using h₂ x hx⟩

theorem quadratic (dom : Domain Ω Γ)
    {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw₀ : ∀ x ∈ frontier Ω, w x = 0)
    (hl : ∀ x ∈ Ω, planarLap w x = -1)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (ht : ∀ x ∈ Ω, 0 ≤ w x ∧ w x ≤ L * wallDist Ω x ∧
      c ≤ ‖gradient w x‖^2 + wallDist Ω x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 ≤ q → 0 ≤ B → 0 ≤ ε →
      ∀ u : Plane → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, |planarLap u x| ≤ B) →
        (∀ x ∈ Ω, q < wallDist Ω x → |planarLap u x| ≤ ε) →
        ∀ x ∈ Ω, |u x| ≤ C * (B*q^2) + ε * w x := by
  obtain ⟨C,hC,hbar⟩ := quadratic_barrier hw hw₀ hl hL hc ht
  refine ⟨C,hC,?_⟩
  intro q B ε hq hB hε u hu hu₀ hbound hfar x hx
  let F (s : ℝ) := C * ((B+s)*(q+s)^2) + (ε+s) * w x
  have hF : Continuous F := by unfold F; fun_prop
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (C * (B*q^2) + ε * w x)) := by
    simpa only [F,add_zero] using (hF.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : 0 < s := hs
  obtain ⟨g,hg,hg₀,hg'⟩ := hbar (q+s) (B+s) (ε+s) (add_pos_of_nonneg_of_pos hq hs₀)
    (add_nonneg hB hs₀.le) (add_nonneg hε hs₀.le)
  refine le_trans (strict_compare dom.isOpen dom.bounded hg hu (fun z hz => by rw [hu₀ z hz,hg₀ z hz,abs_zero]) ?_ x hx) (hg' x hx).1
  intro y hy
  obtain ⟨_,he,hb⟩ := hg' y hy
  rcases le_or_gt (wallDist Ω y) (q+s) with hnear | hout
  · exact (hb hnear).trans_lt (neg_lt_neg ((hbound y hy).trans_lt (lt_add_of_pos_right B hs₀)))
  · have hdist := (lt_add_of_pos_right q hs₀).trans hout
    exact he.trans_lt (neg_lt_neg ((hfar y hy hdist).trans_lt (lt_add_of_pos_right ε hs₀)))

end SingleControl.Reversal
