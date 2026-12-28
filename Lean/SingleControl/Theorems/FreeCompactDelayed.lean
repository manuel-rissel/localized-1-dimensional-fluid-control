module
public import SingleControl.Theorems.FreeCompactRestart
import Mathlib.Tactic.Linarith

/-! # Compactness in the strong space after any positive delay -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.FreeCompact
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset SingleControl.FreeEvolution
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν l L T a b s d M R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω} {Q : Set (Drive Ω T)}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- On the last part of the delay, a continuous smoothing map takes
compact energy data and compact forces to a compact set in V. -/
theorem strong_image (dom : Domain Ω Γ) (hl : 0 < l) (hL : l ≤ L)
    (hd : d ∈ Ioc 0 T) {C : Set (Energy Ω)} (hc : IsCompact C) (hq : IsCompact Q) :
    ∃ K : Set (X Ω), IsCompact K ∧
      ∀ {ν a b : ℝ}, ν ∈ Icc l L → 0 ≤ a → d ≤ b-a → b ≤ T →
      ∀ y ∈ C, ∀ f ∈ Q, ∀ F : ℝ → H Ω, ⇑f =ᵐ[τ] F →
      ∀ p : EnergyVelocity Ω ν (b-a) y.val (fun t => F (a+t)), ∃ z ∈ K, val Ω z = p.U (b-a) := by
  obtain ⟨U,hU⟩ := smoothing dom hd hl hL
  have hi : IsCompact (Icc 0 T) := isCompact_Icc
  have hj : IsCompact (univ : Set (Icc l L)) := isCompact_univ
  refine ⟨_,(hi.prod (hi.prod (hc.prod (hj.prod hq)))).image U.continuous,?_⟩
  intro ν a b hν ha hab hb y hy f hf F he p
  let w : Parameters Ω (Energy Ω) l L T := (y,⟨ν,hν⟩,f)
  have ht := sub_nonneg.mp (hd.1.le.trans hab)
  obtain ⟨q,hw⟩ := hU a b ha ht hb w F he
  refine ⟨U (a,b,w),⟨_,⟨⟨ha,ht.trans hb⟩,⟨ha.trans ht,hb⟩,hy,mem_univ _,hf⟩,rfl⟩,?_⟩
  have heq := (q.unique p dom (hl.trans_le hν.1)
    (Planar.FreeControl.shift ((Lp.memLp f).ae_eq he) ha hb)).1
    (right_mem_Icc.mpr (sub_nonneg.mpr ht))
  simpa only [add_sub_cancel] using (hw _ (right_mem_Icc.mpr hab)).trans heq

/-- A single compact subset of V contains every final velocity. The energy
ball, positive delay and compact force family are fixed before the times,
the viscosity, the initial velocity and the representative of the force. -/
theorem compact_delay (dom : Domain Ω Γ) (hl : 0 < l) (hL : l ≤ L)
    (hd : d ∈ Ioc 0 T) (M : ℝ) (hq : IsCompact Q) :
    ∃ K : Set (X Ω), IsCompact K ∧
      ∀ {ν a b : ℝ}, ν ∈ Icc l L → 0 ≤ a → d ≤ b-a → b ≤ T →
      ∀ {x : H Ω}, ‖x‖ ≤ M → ∀ f ∈ Q, ∀ F : ℝ → H Ω, ⇑f =ᵐ[τ] F →
      ∀ p : EnergyVelocity Ω ν (b-a) x (fun t => F (a+t)), ∃ z ∈ K, val Ω z = p.U (b-a) := by
  obtain ⟨R,hR⟩ := hq.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs := half_pos hd.1
  obtain ⟨C,hC,h⟩ := compact_cut dom hl hs M R
  obtain ⟨K,hK,k⟩ := strong_image dom hl hL ⟨hs,(half_lt_self hd.1).le.trans hd.2⟩ hC hq
  refine ⟨K,hK,?_⟩
  intro ν a b hν ha hab hb x hx f hf F he p
  have hF := (Lp.memLp f).ae_eq he
  have ht := sub_nonneg.mp (hd.1.le.trans hab)
  have hit := (half_lt_self hd.1).le.trans hab
  obtain ⟨y,hy,heq⟩ := h hν.1 hit hx (Planar.FreeControl.shift hF ha hb)
    (force_cost he (hR f hf) ha ht hb) p
  obtain ⟨q,hq⟩ := cut dom hF ha hb ⟨hs.le,hit⟩ p heq
  obtain ⟨z,hz,hv⟩ := k hν (add_nonneg ha hs.le) (by linarith only [hab]) hb y hy f hf F he q
  exact ⟨z,hz,hv.trans hq⟩

end SingleControl.Theorems.FreeCompact
