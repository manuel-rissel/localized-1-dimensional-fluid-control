module

public import SingleControl.CollarCutRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Single-leg model endpoints for actual survivors, even at zero clearance
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

open PacketCut
open scoped NNReal

namespace Auxiliary

def raised (l : Leg U) : Leg U := { l with time := l.time * exp |(l.n:ℝ)| }

def extended (l : Leg U) (b z : Plane) :=
  ((raised l).velocity b ∘ wallProj) (z+(0,1))

theorem extended_eq (l : Leg U) (b : Plane) {x : Plane} (hx : -1 ≤ x.2) :
    extended l b x = l.velocity b x := by
  have he : 0 ≤ (x+((0,1):Plane)).2 := by simp;linarith
  rw [extended,Function.comp_apply,wallProj_eq he,SingleControl.CollarWave.Basis.formula,
    SingleControl.CollarWave.Basis.formula]
  simp only [raised,SingleControl.CollarWave.Basis.modeField,SingleControl.CollarWave.Basis.damp,
    SingleControl.CollarWave.Basis.gain,Prod.fst_add,Prod.snd_add,add_zero,smul_smul]
  congr 1
  rw [mul_add,mul_one,exp_add,exp_neg]
  field_simp

theorem extension (l : Leg U) (A : ℝ) :
    ∃ (M : ℝ) (K : ℝ≥0), 0 ≤ M ∧ ∀ b : Plane, ‖b‖ ≤ A →
      (∀ x, ‖extended l b x‖ ≤ M) ∧ LipschitzWith K (extended l b) := by
  obtain ⟨M,K,hM,he⟩ := extended_leg (raised l) A
  refine ⟨M,K,hM,?_⟩
  intro b hb
  obtain ⟨hm,hk⟩ := he b hb
  refine ⟨fun x => hm (x+(0,1)),LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  exact (hk.dist_le_mul (x+(0,1)) (y+(0,1))).trans_eq (by rw [dist_add_right])

variable {K : ℝ≥0} {b : Plane} {M C ε : ℝ}

theorem nearby (hk : LipschitzWith K (extended l b))
    (hm : 0 ≤ M) (hb : ∀ x, ‖extended l b x‖ ≤ M) (hC : 0 ≤ C)
    (hε : gronwallBound 0 K C 1 < min ε 1)
    {g g' : ℝ → Plane}
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, dist (g' t) (l.velocity b (g t)) ≤ C)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (g t).2) :
    ∃ v, Route b univ [l] (g 0) v ∧ dist (g 1) v ≤ ε := by
  obtain ⟨v,hv₀,hv⟩ := clipped_path hk hm hb (g 0)
  have hu : ContinuousOn g (Icc (0:ℝ) 1) :=
    fun _ ht => (hg _ ht).continuousAt.continuousWithinAt
  have hv' : ContinuousOn v (Icc (0:ℝ) 1) :=
    fun _ ht => (hv _ ht).continuousAt.continuousWithinAt
  have h₁ (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      dist (g' t) (extended l b (g t)) ≤ C := by
    have ht' := Ico_subset_Icc_self ht
    rw [extended_eq l b ((by norm_num : (-1:ℝ) ≤ 0).trans (hd _ ht'))]
    exact he _ ht'
  have h₂ := dist_le_of_approx_trajectories_ODE (v := fun _ => extended l b)
    (f' := g') (g' := fun t => extended l b (v t)) (δ := 0) (εg := 0)
    (fun _ => hk) hu (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h₁ hv' (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => by simp) (by rw [hv₀,dist_self])
  have h₃ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (g t) (v t) < min ε 1 := by
    have h := h₂ t ht
    rw [add_zero,sub_zero] at h
    exact h.trans_lt ((gronwallBound_mono le_rfl hC K.coe_nonneg ht.2).trans_lt hε)
  refine ⟨v 1,?_,((lt_min_iff.mp (h₃ _ (right_mem_Icc.mpr zero_le_one))).1.le)⟩
  rw [← hv₀]
  refine .leg l v ?_ (fun _ _ => mem_univ _)
  intro t ht
  have h₄ := (lt_min_iff.mp (h₃ _ ht)).2
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h₄
  have ht' : -1 ≤ (v t).2 := by linarith [(abs_lt.mp h₄.2).2,hd _ ht]
  rw [← extended_eq l b ht']
  exact hv _ ht

theorem eventual_route (l : Leg U) (A : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b : Plane, ‖b‖ ≤ A → ∀ g g' : ℝ → Plane,
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t) →
      (∀ t ∈ Icc (0:ℝ) 1, dist (g' t) (l.velocity b (g t)) ≤ C*h) →
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (g t).2) →
      ∃ v, Route b univ [l] (g 0) v ∧ dist (g 1) v ≤ ε := by
  obtain ⟨M,K,hM,hk⟩ := extension l A
  have ht : Tendsto (fun h => C*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  have he : gronwallBound 0 K 0 1 < min ε 1 := by
    unfold gronwallBound
    split <;> simpa using lt_min hε zero_lt_one
  filter_upwards [((gronwallBound_continuous_ε 0 K 1).continuousAt.tendsto.comp ht).eventually
    (gt_mem_nhds he),eventually_small] with h h₁ hh
  intro b hb g g'
  exact nearby (hk b hb).2 hM (hk b hb).1 (mul_nonneg hC hh.1.le) h₁

end Auxiliary
end SingleControl.CollarWave
