module
public import SingleControl.FrontRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two boundary tests for a regularized front -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m a d F : Plane → ℝ} (Y : Extension.Flow K m)
    {ε : ℝ}

structure Tests (Ω : Set Plane) (Y : Extension.Flow K m) (a d F : Plane → ℝ) (ε : ℝ) : Prop where
  boundary : ∀ x ∈ frontier Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    |ψ t * F x - factor a d x * profile (P s + rate Y d x s t 0 0)| < ε
  initial : ∀ x ∈ frontier Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
    z ≤ P s + rate Y d x s 0 0 0 → |factor a d x * profile z| < ε

theorem profile_bound : ∃ B > 0, (∀ t, |profile t| ≤ B) ∧ (∀ t ∈ Icc (0:ℝ) 1, |ψ t| ≤ B) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    profile_continuous.continuousOn
  have h (t) : |profile t| ≤ |M| + 1 := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · exact ((hM t ht).trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
    have he : profile t = 0 := by
      rcases lt_or_ge t 0 with h|h
      · exact profile_left h.le
      exact profile_right (le_of_not_ge fun he => ht ⟨h,he⟩)
    rw [he,abs_zero]
    positivity
  exact ⟨_,by positivity,h,fun t ht => (profile_eval ht) ▸ h (P t)⟩

theorem tests (hε : 0 < ε) :
    ∃ η > 0, ∀ {ρ b : Plane → ℝ}, Injection.Depth Ω ρ →
      (∀ x ∈ frontier Ω, F x ≠ 0 → 0 < speed ρ Y.Z x) →
      Regularizes Ω F (speed ρ Y.Z) b η →
      Tests Ω Y (weight (speed ρ Y.Z) F) (delay ρ b) F ε := by
  obtain ⟨B,hB,hp,hq⟩ := profile_bound
  let η := ε / (4*B)
  have ht : 0 < η := by unfold η; positivity
  have hsmall : η * B = ε/4 := by unfold η; field_simp
  refine ⟨η,ht,?_⟩
  intro ρ b h hon hb
  let A := factor (weight (speed ρ Y.Z) F) (delay ρ b)
  have hlow {x} (hx : x ∈ frontier Ω) (hh : |F x| < η) : |A x| ≤ 2 * η := by
    have htr : |A x - F x| ≤ η := (hb.trace h ht hon hx).1
    linarith [abs_sub_abs_le_abs_sub (A x) (F x)]
  have hhigh {x} (hx : x ∈ frontier Ω) (hh : η ≤ |F x|) :
      A x = F x ∧ fderiv ℝ (delay ρ b) x (Y.Z x) = 1 := by
    have h₀ := (hb.2.1 x).1
    rw [hb.2.2 x hx hh] at h₀
    constructor
    · unfold A factor weight
      rw [hb.norm h hx,hb.2.2 x hx hh,inv_pow,mul_assoc,mul_inv_cancel₀
        (pow_ne_zero _ h₀.ne'),mul_one]
    · rw [hb.derivative h hx,smul_apply,smul_eq_mul,neg_apply,hb.2.2 x hx hh]
      exact inv_mul_cancel₀ h₀.ne'
  constructor
  · intro x hx s hs t ht'
    rcases le_or_gt η |F x| with hh|hh
    · obtain ⟨he,hr⟩ := hhigh hx hh
      unfold A at he
      rw [he,rate_zero,hr,mul_one,add_sub_cancel,profile_eval ht',mul_comm,sub_self,abs_zero]
      exact hε
    · apply (abs_sub _ _).trans_lt
      rw [abs_mul,abs_mul]
      have hm := add_le_add (mul_le_mul (hq t ht') hh.le (abs_nonneg _) hB.le)
        (mul_le_mul (hlow hx hh) (hp (P s + rate Y (delay ρ b) x s t 0 0))
          (abs_nonneg _) (by positivity))
      exact hm.trans_lt (by linarith)
  · intro x hx s hs z hz hz'
    rcases le_or_gt η |F x| with hh|hh
    · have hr := (hhigh hx hh).2
      rw [rate_zero,hr,mul_one,P_zero] at hz'
      rw [profile_left (by linarith : z ≤ 0),mul_zero,abs_zero]
      exact hε
    rw [abs_mul]
    exact (mul_le_mul (hlow hx hh) (hp z) (abs_nonneg _) (by positivity)).trans_lt (by linarith)

end SingleControl.Reversal
