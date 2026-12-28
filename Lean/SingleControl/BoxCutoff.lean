module
public import SingleControl.Rounded
public import Boundary.SmoothCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Confining the smooth Hamiltonian to the open rectangle -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton.Box
open Real LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable (B : Box) {m : ℕ}

def rect := {x : Plane | |x.1 - B.o.1| < B.a ∧ |x.2 - B.o.2| < B.b}

theorem power_nonneg (m : ℕ) (x : Plane) : 0 ≤ B.power m x := by
  unfold power
  positivity

theorem power_smooth (m : ℕ) : ContDiff ℝ ∞ (B.power m) := by
  unfold power
  fun_prop

theorem inside {x : Plane} (hx : B.power m x < 1) : x ∈ B.rect := by
  have scale {y a : ℝ} (ha : 0 < a) (hy : ((y / a)^2)^m < 1) : |y| < a := by
    by_contra! he
    have hl : 1 ≤ |y / a| := by
      rw [abs_div,abs_of_pos ha,le_div_iff₀ ha,one_mul]
      exact he
    apply hy.not_ge
    rw [← sq_abs]
    exact one_le_pow₀ (one_le_pow₀ hl)
  unfold power at hx
  exact ⟨scale B.ha ((le_add_of_nonneg_right (by positivity)).trans_lt hx),
    scale B.hb ((le_add_of_nonneg_left (by positivity)).trans_lt hx)⟩

theorem compact_band {l u : ℝ} (hu : u < 1) (m : ℕ) :
    IsCompact (B.power m ⁻¹' Icc l u) := by
  apply (isCompact_closedBall B.o (max B.a B.b)).of_isClosed_subset
    (isClosed_Icc.preimage (B.power_smooth m).continuous)
  intro x hx
  have ht := B.inside (show B.power m x < 1 from hx.2.trans_lt hu)
  rw [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_max ht.1.le ht.2.le

theorem cutoff (m : ℕ) {l u : ℝ} (hl : 0 < l) (hu : u < 1) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B.rect ∧
      EqOn ψ (B.energy m) (B.power m ⁻¹' Icc l u) := by
  let U := B.power m ⁻¹' Ioo 0 1
  have ho : IsOpen U := isOpen_Ioo.preimage (B.power_smooth m).continuous
  have hs : B.power m ⁻¹' Icc l u ⊆ U :=
    preimage_mono (Icc_subset_Ioo hl hu)
  have hd : ContDiffOn ℝ ∞ (B.energy m) U :=
    (B.power_smooth m).contDiffOn.rpow_const_of_ne (fun x hx => hx.1.ne')
  obtain ⟨ψ,hψ,hc,ht,he,-⟩ := smooth_restriction (B.compact_band hu m) ho hs hd
  exact ⟨ψ,hψ,hc,ht.trans (fun x hx => B.inside (m := m) hx.2),he⟩

end SingleControl.Hamilton.Box
