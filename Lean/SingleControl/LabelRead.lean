module
public import SingleControl.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pulling the observation region and the transported tests back to initial coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}


def region (t b : ℝ) (C : Set Plane) (r : ℝ) := label Y Z t b ⁻¹' thickening r C

def Uniform (T R L : ℝ) :=
  0 ≤ L ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Icc (0:ℝ) 1,
    ∀ x ∈ closedBall (0:Plane) R, ∀ y ∈ closedBall (0:Plane) R,
      dist (label Y Z t b x) (label Y Z t b y) ≤ L * dist x y

def Sample (H : Set Plane) (f : Plane → ℝ) (M N : ℝ) :=
  0 ≤ N ∧ ∀ x, |f x| ≤ M ∧ (f x ≠ 0 → x ∈ H) ∧ ∀ y, |f x - f y| ≤ N * dist x y

variable {Y Z} {b b' t' q M N ρ ρ' : ℝ} {H I : Set Plane} {a : Plane → ℝ → Plane}

theorem Leg.safe (h : Leg Y Z T r t b t' b' a) (hg : Guard Y Z Ω I C H T R r d)
    (hρ' : ρ' ≤ r) :
    Clear Ω (region Y Z t' b' C ρ') I R d a := by
  intro x _ hx s hs
  obtain ⟨u,hu,v,hv,he⟩ := (h.2.2 x).2.2 s hs
  have hp := hg.2 u hu _ (thickening_mono hρ' C hx) v hv
  rw [he]
  exact ⟨hp.1,hp.2.1⟩

theorem Leg.read (h : Leg Y Z T r t b t' b' a) (hg : Guard Y Z Ω I C H T R r d)
    (hl : Uniform Y Z T R L) (hs : Sample H f M N) (hρ' : ρ' ≤ r)
    (hρ : ρ' + L*q ≤ ρ) (hq : q ∈ Icc (0:ℝ) d) :
    Readable Ω (region Y Z t b C ρ) (region Y Z t' b' C ρ') a
      (f ∘ label Y Z t b) (f ∘ label Y Z t' b') M q (N*(L*q)) := by
  intro x hx hx'
  have hz := (h.2.2 x).2.1
  have hL := hl.1
  let z := label Y Z t' b' x
  have hmem : z ∈ thickening r C := thickening_mono hρ' C hx'
  refine ⟨(hs.2 z).1,?_,?_⟩
  · intro y hy hd
    have hball := (h.safe hg hρ' x hx hx' 0 (left_mem_Icc.mpr zero_le_one)).1
    have hv := hl.2 _ h.1 _ h.2.1 _ (hg.1 hy) _ hball
    rw [hz] at hv
    have he := hv.trans (mul_le_mul_of_nonneg_left hd.le hL)
    refine ⟨?_,((hs.2 _).2.2 _).trans (mul_le_mul_of_nonneg_left he hs.1)⟩
    obtain ⟨w,hw,hw'⟩ := mem_thickening_iff.mp (show z ∈ thickening ρ' C from hx')
    refine mem_thickening_iff.mpr ⟨w,hw,(dist_triangle _ z _).trans_lt ?_⟩
    exact (add_lt_add_of_le_of_lt he hw').trans_le ((add_comm _ _).le.trans hρ)
  · intro s hs' y hy hd
    have hz' : f z = 0 := by
      by_contra hn
      obtain ⟨u,hu,v,hv,he⟩ := (h.2.2 x).2.2 s hs'
      rw [he] at hd
      exact hd.not_ge (hq.2.trans ((hg.2 u hu z hmem v hv).2.2 ((hs.2 z).2.1 hn) y hy))
    change |f z| ≤ _
    rw [hz',abs_zero]
    exact mul_nonneg hs.1 (mul_nonneg hL hq.1)

end SingleControl.Reversal
