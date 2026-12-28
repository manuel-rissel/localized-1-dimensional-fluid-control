module
public import SingleControl.CycleMesh
public import SingleControl.Excursions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform excursions inside one comparison cycle -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology

variable {K D : Set Plane} {u v : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow D v)

def radius := Y.bounded.choose + gain * Z.bounded.choose

theorem radius_nonneg : 0 ≤ radius Y Z :=
  add_nonneg ((norm_nonneg _).trans (Y.bounded.choose_spec 0))
    (mul_nonneg gain_pos.le ((norm_nonneg _).trans (Z.bounded.choose_spec 0)))

theorem excursion {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (ha : |a| ≤ σ) (hb : |b| ≤ σ^3*gain) (x : Plane) :
    dist (Y.Φ a (Z.Φ b x)) x ≤ σ * radius Y Z := by
  have h : σ^3 ≤ σ := pow_le_of_le_one hσ.1 hσ.2 (by decide)
  have hz := displacement Z x (hb.trans (mul_le_mul_of_nonneg_right h gain_pos.le))
  apply (dist_triangle _ (Z.Φ b x) _).trans
  exact (add_le_add (displacement Y _ ha) hz).trans_eq (by unfold radius; ring)

theorem loop {σ s : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (x : Plane) :
    dist (plus Y Z σ s x) x ≤ σ * radius Y Z ∧
    dist (minus Y σ s (plus Y Z σ 1 x)) x ≤ σ * radius Y Z := by
  have hp : P s ∈ Icc (0:ℝ) 1 := (forward ⟨s,hs⟩).property
  have h := mul_le_of_le_one_right hσ.1 hp.2
  have h₀ := mul_nonneg hσ.1 hp.1
  have h₃ := pow_nonneg hσ.1 3
  constructor
  · apply excursion Y Z hσ _ _ x
    · rwa [abs_of_nonneg h₀]
    · rw [abs_of_nonneg (mul_nonneg h₃ (accrued_range hs).1)]
      exact mul_le_mul_of_nonneg_left (accrued_range hs).2 h₃
  · rw [minus,plus,← Y.group,P_one,mul_one]
    apply excursion Y Z hσ _ _ x
    · rw [neg_mul,abs_of_nonneg (by linarith : 0 ≤ -(σ * P s) + σ)]
      linarith
    · exact (abs_of_nonneg (mul_nonneg h₃ gain_pos.le)).le

theorem clearance {t δ : ℝ} {A : Set Plane} (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Plane,
      (∀ r ∈ Icc (0:ℝ) t, ∀ y ∈ A, δ ≤ dist (Z.Φ r x) y) →
      ∀ i ≤ n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ A,
        let σ := width t n
        let z := (step Y Z σ)^[i] x
        δ/2 < dist (plus Y Z σ s z) y ∧ δ/2 < dist (minus Y σ s (plus Y Z σ 1 z)) y := by
  have hw := (width_zero t).mul_const (radius Y Z)
  rw [zero_mul] at hw
  filter_upwards [eventually_gt_atTop (0:ℕ), (width_zero t).eventually
    (gt_mem_nhds zero_lt_one), hw.eventually (gt_mem_nhds (half_pos hδ))]
    with n hn h₁ h₂
  intro x hx i hi s hs y hy
  have hn' := (width_pos ht hn).le
  have hg := gain_pos
  have hr : (i:ℝ) * (width t n ^ 3 * gain) ∈ Icc (0:ℝ) t := by
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)).trans_eq ?_⟩
    rw [← mul_assoc,calibration ht hn,div_mul_cancel₀ _ hg.ne']
  have hh := hx _ hr y hy
  dsimp only
  rw [grid]
  have hh' {a b : Plane} (ha : δ ≤ dist a y) (hb : dist b a ≤ width t n * radius Y Z) :
      δ/2 < dist b y := by
    linarith only [ha,hb,h₂,dist_triangle a b y,dist_comm a b]
  have hh'' := loop Y Z ⟨hn',le_of_lt h₁⟩ hs (Z.Φ (i * (width t n ^ 3 * gain)) x)
  exact ⟨hh' hh hh''.1,hh' hh hh''.2⟩

end SingleControl.Reversal
