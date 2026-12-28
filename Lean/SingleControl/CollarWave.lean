module

public import SingleControl.CollarPush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The band wave estimate for actual admissible flows
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 850000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

theorem Band.in_shell (b : Band f Ω E δ R) {x : Plane} (hx : x ∈ Ω)
    (hr : x ∈ shell f (R/4)) :
    ∃ s ∈ Icc 0 L, ∃ d ∈ Ioo 0 δ, |d| < R/4 ∧ f.chart s d = x := by
  obtain ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩ := hr
  have hd' := abs_lt.mpr hd
  have hj : |d| ≤ R := by linarith [b.positive]
  refine ⟨_,Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length s),d,⟨(b.side s d hj).mp hx,?_⟩,
    hd',reduce_label f _ _⟩
  exact (le_abs_self _).trans_lt (hj.trans_lt b.small)

namespace Projection
variable (P : Projection w z f R)

/-- Scaled velocity with the full phase and depth dependence retained. -/
def rate (h : ℝ) (V : Plane → Plane) (x : Plane) : Plane :=
  h⁻¹ • fderiv ℝ P.P x (V x)

def localModel (l : Leg U) (h : ℝ) (x : Plane) : Plane :=
  l.velocity (P.B x) (P.scaled h x)

theorem approximate (b : Band f Ω E δ R) (χ : Cut R)
    (ha : w.Matches z (tsupport l.a.toFun)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ω, x ∈ shell f (R/4) →
      ‖fderiv ℝ P.P x (Extension.field ((w.packet z χ l ha).physical f h) x) -
        h • P.localModel l h x‖ ≤ M * h^2 := by
  let p := w.packet z χ l ha
  obtain ⟨c,hc⟩ := p.rate
  obtain ⟨M,hM,hm⟩ := p.sample_bound hc (p.deviation_continuous b c z)
  refine ⟨M,hM,?_⟩
  intro h hh x hx hr
  obtain ⟨s,hs,d,hd,hr',rfl⟩ := b.in_shell hx hr
  rw [localModel,← Profile.leading_model P χ ha h s hr',p.pushed P rfl b hh.1 c s hd.1 hr',
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm M]
  have he : exp (-(c*(d/h))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.1.le (div_nonneg hd.1.le hh.1.le)))
  exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) he)
    (hm _ hh _ hs _ (Ioo_subset_Icc_self hd)) (norm_nonneg _) (sq_nonneg _)

theorem band_wave (b : Band f Ω E δ R) (dom : Domain Ω Γ) (χ : Cut R)
    (ha : w.Matches z (tsupport l.a.toFun)) (m : Major l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ A : Action w f Ω, A.coeff = m.coeff h →
      ∀ x ∈ Ω, x ∈ shell f (R/4) →
        ‖P.rate h A.flow.Z x - P.localModel l h x‖ ≤ M*h := by
  obtain ⟨C,hC,hc⟩ := P.approximate b χ ha
  obtain ⟨B,hB,hb⟩ := major_correction b dom z χ ha m
  obtain ⟨D,hd⟩ := b.tube.compact.exists_bound_of_continuousOn
    (P.smP.continuous_fderiv (by simp)).continuousOn
  refine ⟨|D| * B+C,by positivity,?_⟩
  filter_upwards [hb,eventually_small] with h h₀ hh
  intro A hA x hx hr
  have hh' := hh.1
  let F := fderiv ℝ P.P x
  let V := Extension.field ((w.packet z χ l ha).physical f h) x
  have h₁ : ‖F (A.flow.Z x) - F V‖ ≤ |D| * (B*h^2) := by
    rw [← map_sub]
    exact (F.le_opNorm _).trans (mul_le_mul ((hd x (subset_closure hx)).trans (le_abs_self _))
      (h₀ A hA x hx) (norm_nonneg _) (abs_nonneg _))
  have ht := dist_triangle (F (A.flow.Z x)) (F V) (h • P.localModel l h x)
  simp only [dist_eq_norm] at ht
  have h₂ := ht.trans
    (add_le_add h₁ (hc h hh x hx hr))
  rw [rate,show h⁻¹ • fderiv ℝ P.P x (A.flow.Z x) - P.localModel l h x =
    h⁻¹ • (F (A.flow.Z x) - h • P.localModel l h x) by
      rw [smul_sub,inv_smul_smul₀ hh'.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh'),inv_mul_le_iff₀ hh']
  exact h₂.trans_eq (by ring)

end Projection
end SingleControl.CollarWave
