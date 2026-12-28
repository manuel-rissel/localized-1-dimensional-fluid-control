module
public import SingleControl.SignedNormal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided clearance along the actual backward path -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Separate
variable {I : Set ℝ} {k : Probe I} {b : List (Probe I × ℝ)}

theorem extend_clear {g : Extension.Flow K ψ} (hc : IsCompact C) (ht : 0 ≤ t)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc 0 t, g.Φ r x ∉ inlet c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ r ∈ Icc (-δ) t, g.Φ r x ∉ inlet c := by
  have hi : ({0} : Set ℝ) ×ˢ C ⊆ (joint g) ⁻¹' (inlet c)ᶜ := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    subst r
    exact hs x hx 0 ⟨le_rfl,ht⟩
  obtain ⟨V,W,hV,_,hv,hw,hs'⟩ := generalized_tube_lemma isCompact_singleton
    hc ((inlet_closed c).isOpen_compl.preimage g.joint.continuous) hi
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton 0)))
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x hx r hr
  rcases le_total 0 r with h|h
  · exact hs x hx r ⟨h,hr.2⟩
  have hr' : r ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos h]
    linarith only [hδ,hr.1]
  exact @hs' (r,x) ⟨hball hr',hw hx⟩

/-- Split each leg into finitely many pieces. Only the first piece
requires clearance outside the original interval, supplied by compactness. -/
theorem subdivide (g : Extension.Flow K ψ)
    (step : ∀ D : Set Plane, IsCompact D → D ⊆ closure Ω → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ D, ∀ r, |r| ≤ |d| → g.Φ r x ∉ inlet c) →
        Move dom p Y D (g.Φ d) ∧ MapsTo (g.Φ d) D (closure Ω))
    (hc : IsCompact C) (hi : C ⊆ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc 0 t, g.Φ r x ∉ inlet c) :
    Move dom p Y C (g.Φ t) ∧ MapsTo (g.Φ t) C (closure Ω) := by
  obtain ⟨δ,hδ,hclear⟩ := extend_clear (g := g) hc ht hs
  obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg ht hδ.le) hn
  let d := t/n
  have hd : 0 ≤ d := div_nonneg ht hn'.le
  have hd' : d < δ := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  have he : (n:ℝ) * d = t := mul_div_cancel₀ _ hn'.ne'
  have h (i : ℕ) (hi' : i ≤ n) :
      Move dom p Y C (g.Φ (i*d)) ∧ MapsTo (g.Φ (i*d)) C (closure Ω) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul,show g.Φ 0 = id from funext g.identity]
      exact ⟨identity dom p Y C,fun _ hx => hi hx⟩
    | succ i ih =>
      obtain ⟨hm,hp⟩ := ih (Nat.le_of_succ_le hi')
      have ht' : (i:ℝ)*d + d ≤ t := by
        have h₀ : ((i+1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr hi'
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,he] using
          mul_le_mul_of_nonneg_right h₀ hd
      have hs' : ∀ x ∈ g.Φ (i*d) '' C, ∀ r, |r| ≤ |d| → g.Φ r x ∉ inlet c := by
        rintro _ ⟨x,hx,rfl⟩ r hr
        rw [← g.group]
        rw [abs_of_nonneg hd,abs_le] at hr
        exact hclear x hx _ ⟨by linarith only [hd',hr.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd],
          by linarith only [hr.2,ht']⟩
      obtain ⟨h₁,h₂⟩ := step _ (hc.image hm.cont) (image_subset_iff.mpr hp) d hd hs'
      have ht'' : g.Φ ((↑(i+1:ℕ):ℝ)*d) = g.Φ d ∘ g.Φ (i*d) := by
        funext x
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,g.group,Function.comp_apply]
      rw [ht'']
      exact ⟨hm.comp h₁,fun _ hx => h₂ (mem_image_of_mem _ hx)⟩
  exact he ▸ h n le_rfl

theorem permitted_forward (hY : ProfileLift p Y) (hk : Probe.permitted p (traces dom p Y) k)
    (hc : IsCompact C) (hi : C ⊆ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc 0 t, (motion dom p k).Φ r x ∉ inlet c) :
    Move dom p Y C ((motion dom p k).Φ t) ∧ MapsTo ((motion dom p k).Φ t) C (closure Ω) := by
  refine subdivide (motion dom p k) ?_ hc hi ht hs
  intro D hD hD' d hd hs'
  exact ⟨permitted_move hY k hk hD hD' hd hs',permitted_closed (k := k) hk hD' hd hs'⟩

end SingleControl.Signed
