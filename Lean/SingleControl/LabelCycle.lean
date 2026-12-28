module
public import SingleControl.LabelRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local transport through a full nonlinear cycle -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}


theorem Sample.enlarge (h : Sample H f M N) (hm : M ≤ M') : Sample H f M' N :=
  ⟨h.1,fun x => ⟨(h.2 x).1.trans hm,(h.2 x).2⟩⟩

def FollowsLeg (Ω I : Set Plane) (R d : ℝ) (a : Plane → ℝ → Plane)
    (x y : Scalar Ω) (M M' q ι : ℝ) :=
  ∀ A, Clear Ω A I R d a → ∀ β, Moves Ω A a x y β M M' q ι

theorem Leg.transport (h : Leg Y Z T r t b t' b' a) (hg : Guard Y Z Ω I C H T R r d)
    (hl : Uniform Y Z T R L) (hs : Sample H f M N) (hρ' : ρ' ≤ r)
    (hρ : ρ' + L*q ≤ ρ) (hq : q ∈ Icc (0:ℝ) d) (he : 0 ≤ ε)
    (hm : FollowsLeg Ω I R d a x y M M' q ι)
    (hx : Tracks (region Y Z t b C ρ) x (f ∘ label Y Z t b) B M ε) :
    Tracks (region Y Z t' b' C ρ') y (f ∘ label Y Z t' b') (B+ι) M' (ε+N*(L*q)+ι) :=
  hm _ (h.safe hg hρ') _ _ _ _ _ _ he (mul_nonneg hs.1 (mul_nonneg hl.1 hq.1))
    hx (h.read hg hl hs hρ' hρ hq)

def FollowsCycle (Ω I : Set Plane) (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    (R d σ q : ℝ) (x z : Scalar Ω) (M M' : ℝ) :=
  M ≤ M' ∧ ∃ y, FollowsLeg Ω I R d (posPath Y Z σ) x y M M' q q ∧
    FollowsLeg Ω I R d (negPath Y σ) y z M' M' q q

def toll (N L q : ℝ) := 2*(N*(L*q)+q)

theorem FollowsCycle.transport (h : FollowsCycle Ω I Y Z R d σ q x z M M')
    (hg : Guard Y Z Ω I C H T R r d) (hl : Uniform Y Z T R L) (hs : Sample H f M N)
    (hρ : ρ ≤ r) (hq : q ∈ Icc (0:ℝ) d) (he : 0 ≤ ε)
    (hσ : σ ∈ Icc (0:ℝ) r) (hσ' : σ ≤ 1) (ht : 0 ≤ t) (ht' : t + σ^3*gain ≤ T)
    (hx : Tracks (region Y Z t 0 C ρ) x (f ∘ label Y Z t 0) B M ε) :
    Tracks (region Y Z (t+σ^3*gain) 0 C (ρ-2*(L*q))) z
      (f ∘ label Y Z (t+σ^3*gain) 0) (B+2*q) M' (ε + toll N L q) := by
  obtain ⟨hm,y,hp,hn⟩ := h
  have hu := mul_nonneg hl.1 hq.1
  have ha := (pos_leg Y Z ht hσ ht').transport hg hl hs
    ((sub_le_self ρ hu).trans hρ) (sub_add_cancel _ _).le hq he hp hx
  have hc := add_nonneg ht (mul_nonneg (pow_nonneg hσ.1 3) gain_pos.le)
  have hb := (neg_leg Y Z ⟨hc,ht'⟩ hσ hσ').transport hg hl (hs.enlarge hm)
    (show ρ-2*(L*q) ≤ r by linarith only [hu,hρ]) (by linarith only [hu]) hq
    (add_nonneg (add_nonneg he (mul_nonneg hs.1 hu)) hq.1) hn ha
  exact hb.enlarge (by linarith) le_rfl (by unfold toll; linarith)

end SingleControl.Reversal
