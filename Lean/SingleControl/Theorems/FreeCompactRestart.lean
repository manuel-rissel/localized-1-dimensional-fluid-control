module
public import SingleControl.Theorems.IntegratedCurl
public import SingleControl.FreeEvolutionSmoothing
public import SingleControl.JointWallBounded
public import SingleControl.ResetEvolutionCompact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Energy data at an interior cut of a free interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.FreeCompact
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset SingleControl.FreeEvolution
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν l L T a b s d M R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω} {Q : Set (Drive Ω T)}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- A bound on the whole force family also bounds each elapsed-time force. -/
theorem force_cost {f : Drive Ω T} (hf : ⇑f =ᵐ[τ] F) (hr : ‖f‖ ≤ R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    cost (fun t => F (a+t)) 0 (b-a) ≤ R^2 := by
  rw [IntegratedCurl.shifted_cost _ hab]
  have hc : cost F 0 T = cost f 0 T := by
    rw [cost,cost,restrict_Ioo_eq_restrict_Icc]
    apply integral_congr_ae
    filter_upwards [hf] with t h
    rw [h]
  refine (cost_mono (Ioo_subset_Ioo ha hb) ((Lp.memLp f).ae_eq hf)).trans ?_
  rw [hc,full_cost]
  exact pow_le_pow_left₀ (norm_nonneg _) hr 2

private theorem endpoint_congr (p : EnergyVelocity Ω ν T x F) (hx : x = y)
    (hf : F = G) (ht : T = s) :
    ∃ q : EnergyVelocity Ω ν s y G, q.U s = p.U T := by
  subst y G s
  exact ⟨p,rfl⟩

/-- A cut after elapsed time s gives the same terminal velocity in the
evolution starting at physical time a+s. -/
theorem cut (dom : Domain Ω Γ) (hf : MemLp F 2 τ) (ha : 0 ≤ a) (hb : b ≤ T)
    (hs : s ∈ Icc 0 (b-a))
    (p : EnergyVelocity Ω ν (b-a) x (fun t => F (a+t))) (hy : y = p.U s) :
    ∃ q : EnergyVelocity Ω ν (b-(a+s)) y (fun t => F (a+s+t)), q.U (b-(a+s)) = p.U (b-a) := by
  obtain ⟨w,hw,_⟩ := p.restart dom (Planar.FreeControl.shift hf ha hb) hs
  obtain ⟨q,hq⟩ := endpoint_congr (G := fun t => F (a+s+t)) (s := b-(a+s)) w hy.symm
    (by funext t; rw [add_assoc]) (sub_sub _ _ _)
  exact ⟨q,by rw [hq,hw]; simp only [add_sub_cancel]⟩

/-- The first part of the delay puts all solutions in a common compact
subset of the energy space even for merely bounded force families. -/
theorem compact_cut (dom : Domain Ω Γ) (hl : 0 < l) (hs : 0 < s) (M R : ℝ) :
    ∃ C : Set (Energy Ω), IsCompact C ∧
      ∀ {ν T : ℝ}, l ≤ ν → s ≤ T →
      ∀ {x : H Ω} {F : ℝ → H Ω}, ‖x‖ ≤ M → MemLp F 2 (volume.restrict (Icc 0 T)) →
      cost F 0 T ≤ R^2 → ∀ p : EnergyVelocity Ω ν T x F, ∃ y ∈ C, y.val = p.U s := by
  obtain ⟨C,hC,h⟩ := JointWall.bounded_recover dom
    (IntegratedCurl.budget dom l (M^2) (R^2) / s + l⁻¹ * R^2)
  refine ⟨C,hC,?_⟩
  intro ν T hν ht x F hx hf hr p
  have hz := p.strong_value dom (dom.strong_evolution (hl.trans_le hν)) hf s ⟨hs,ht⟩
  have he := Smoothing.budget_at dom (hl.trans_le hν) hs ht hf
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) hr p hz
  refine ⟨recover dom (curl Ω (strongValue Ω (p.U s))),h _ (he.trans ?_),?_⟩
  · refine add_le_add (div_le_div_of_nonneg_right
      (IntegratedCurl.budget_mono dom hl hν (sq_nonneg M) (sq_nonneg R)) hs.le) ?_
    gcongr
  change val Ω (reconstruction dom.curl_bijective (curl Ω _)) = _
  rw [reconstruction_curl,hz]

end SingleControl.Theorems.FreeCompact
