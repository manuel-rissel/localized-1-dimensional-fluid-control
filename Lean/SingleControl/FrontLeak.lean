module
public import SingleControl.FrontPassive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Leakage of the injected part away from the inlet -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane} {F : Plane → ℝ} {s q κ : ℝ}
local notation "μ" => volume.restrict Ω

theorem still (hf : ∀ y ∈ frontier Ω, F y ≠ 0 → y ∈ A) {x : Plane}
    (hs : 0 ≤ s) (hx : q < infDist x A) :
    Sees Ω 0 s 0 (incoming F) x 0 0 0 q := by
  refine ⟨0,fun _ => vector x,?_,Or.inl ⟨rfl,?_⟩,?_⟩
  · refine ⟨le_rfl,hs,le_rfl,?_,⟨fun _ => 0,memLp_const _,?_⟩,rfl⟩
    · exact (contDiff_const (n := (1 : WithTop ℕ∞)) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
    · filter_upwards with t
      exact ⟨hasDerivAt_const t _,by simp⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy
    rw [hy]
    simp
  intro t _ y hy hy'
  have hz : F y = 0 := by
    by_contra hn
    have h := (spatial_distance y x).trans_lt hy'
    rw [dist_comm] at h
    exact hx.not_ge ((infDist_le_dist_of_mem (hf _ hy hn)).trans h.le)
  simp [incoming,hz]

def contraction := Real.exp (-((3+(0:ℝ))*1))/2

theorem contraction_pos : 0 < contraction := by unfold contraction; positivity

theorem leak (dom : Domain Ω Γ) (hf : ∀ y ∈ frontier Ω, F y ≠ 0 → y ∈ A)
    {D : Drift Ω} {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {e : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, |incoming F s x| ≤ M)
    (hκ : 0 < κ) (hz : WallPath κ 1 D z W (incoming F)) (h₀ : z 0 = 0)
    (hn : NearDrift D 0 e 1 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (hbudget : accumulated e s ≤ contraction*q)
    (hscale : 2*κ ≤ (contraction*q)^2) :
    ∀ᵐ x ∂μ, q < infDist x A →
      |z s x| ≤ 2*M * Real.exp (-((contraction*q)^2/(2*κ))) := by
  have hi : ∀ᵐ x ∂μ, |z 0 x| ≤ M := by
    rw [h₀]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx]
    simpa using hM
  have hcmp := hz.compare dom hκ hM hi hm hs
  rw [h₀] at hcmp
  filter_upwards [hcmp] with x hx
  intro hd
  have hde : (contraction*q)^2/(2*κ)*κ ≤ 3/4 * (contraction*q)^2 := by
    field_simp
    nlinarith [sq_nonneg (contraction*q)]
  have h := (still hf hs.1 hd).window dom.isOpen hn hs.2 zero_le_one hq
    ((one_mul _).le.trans hbudget) hscale hde hκ
  simpa using hx 0 0 _ (by simpa using hM) le_rfl h

end SingleControl.Reversal
