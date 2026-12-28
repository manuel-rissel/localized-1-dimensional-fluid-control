module
public import SingleControl.PacketCutStabilityBound
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Restarting a genuine elementary leg at a nearby point -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Metric Filter
open scoped NNReal ContDiff Topology

variable {U : Set ℝ} {κ ε : ℝ}

/-- A complete unit leg of the extended auxiliary equation. -/
theorem clipped_path {X : Pt → Pt} {K : ℝ≥0} {M : ℝ}
    (hk : LipschitzWith K X) (hm : 0 ≤ M) (hb : ∀ z, ‖X z‖ ≤ M) (z : Pt) :
    ∃ v : ℝ → Pt, v 0 = z ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (X (v t)) t := by
  let L : ℝ≥0 := ⟨M,hm⟩
  let A : ℝ≥0 := ⟨M * 2,by positivity⟩
  let t₀ : Icc (-(2:ℝ)) 2 := ⟨0,by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun _ => X) t₀ z A 0 L K := by
    apply IsPicardLindelof.of_time_independent (fun x _ => hb x) hk.lipschitzOnWith
    change M * max (2-0) (0 - -2) ≤ M*2 - 0
    simp
  obtain ⟨v,h₀,hv⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨v,h₀,fun t ht => ?_⟩
  have h₁ : -2 < t := by linarith [ht.1]
  have h₂ : t < 2 := by linarith [ht.2]
  exact (hv t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)

/-- The extension agrees with the original elementary field along both
trajectories. The same restart tolerance serves all parameters in a
bounded set and every point of the lifted half-cylinder. -/
theorem restart_leg (l : Leg U) (A : ℝ) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b : Pt, ‖b‖ ≤ A → ∀ u : ℝ → Pt,
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (l.velocity b (u t)) t) →
      (∀ t ∈ Icc (0:ℝ) 1, κ < (u t).2) → ∀ x : Pt, dist x (u 0) ≤ δ →
        ∃ v : ℝ → Pt, v 0 = x ∧
          (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (l.velocity b (v t)) t) ∧
          ∀ t ∈ Icc (0:ℝ) 1, ∀ q : Pt, dist q (v t) ≤ δ →
            dist q (u t) ≤ ε ∧ κ/2 < q.2 := by
  obtain ⟨M,K,hm,h⟩ := extended_leg l A
  filter_upwards [small_linear (1 + Real.exp (K*1)) (lt_min he (half_pos hk))]
    with δ hδ
  intro b hb u hu hc x hx
  obtain ⟨hM,hK⟩ := h b hb
  obtain ⟨v,hv₀,hv⟩ := clipped_path hK hm hM x
  have hu' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt u ((l.velocity b ∘ wallProj) (u t)) t := by
    rw [Function.comp_apply,wallProj_eq (hk.trans (hc t ht)).le]
    exact hu _ ht
  have close (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (q : Pt) (hq : dist q (v t) ≤ δ) :
      dist q (u t) ≤ ε ∧ κ/2 < q.2 := by
    have h₁ := path_distance hK hv hu' t ht
    rw [hv₀] at h₁
    have ht' : dist q (u t) < min ε (κ/2) := by
      rw [mul_add,mul_one] at hδ
      exact (dist_triangle _ (v t) _).trans_lt
        ((add_le_add hq (h₁.trans (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le))).trans_lt hδ)
    obtain ⟨hε,hκ⟩ := lt_min_iff.mp ht'
    exact ⟨hε.le,by linarith [(abs_le.mp (coords hκ.le).2).1,hc t ht]⟩
  refine ⟨v,hv₀,?_,close⟩
  intro t ht
  have h₁ := (close t ht (v t) (by rw [dist_self]; exact dist_nonneg.trans hx)).2
  have h₂ := hv t ht
  rwa [Function.comp_apply,wallProj_eq ((half_pos hk).trans h₁).le] at h₂

end SingleControl.PacketCut
