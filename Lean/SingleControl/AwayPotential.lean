module
public import SingleControl.AwayBarrier
public import SingleControl.InletApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic potential growth near a wall region separated from the source -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane}

theorem away_potential (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 ≤ q → q < δ/4 → 0 ≤ B → 0 < ε →
      ∀ u : Plane → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, |planarLap u x| ≤ B) →
        (∀ x ∈ Ω, q < infDist x A → |planarLap u x| ≤ ε) →
        ∀ x ∈ Ω, δ/2 ≤ infDist x A → |u x| ≤ C * (B*q^2+ε) * wallDist Ω x := by
  obtain ⟨w,hw,hw₀,hl,hp,hn⟩ := dom.torsion
  obtain ⟨L,c,hL,hc,ht⟩ := dom.wall_coercive hw hw₀ hp hn
  obtain ⟨K,hK,hk⟩ := quadratic dom hw hw₀ hl hL hc ht
  have hd := continuous_infDist_pt A
  obtain ⟨χ,hχ,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_lt hd (continuous_const (y := δ/2))) (isClosed_le hd (continuous_const (y := δ/4)))
    (fun x hx => lt_of_le_of_lt hx (by linarith))
  obtain ⟨M,hm⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (lap_continuous hχ).continuousOn
  refine ⟨(K*|M| + 2)*L, by positivity, ?_⟩
  intro q B ε hq hq' hB hε u hu hu₀ hb hf x hx hx'
  have hh := hk q B ε hq hB hε.le u hu hu₀ hb
    (fun z hz hz' => hf _ hz (hz'.trans_le (infDist_le_infDist_of_subset hA hne)))
  have h := compare_away dom hw hw₀ hl hp hu hu₀ hχ (fun z _ => (hr (mem_range_self z)).1)
    (abs_nonneg M) (by positivity : 0 ≤ K * (B*q^2)) hε
    (fun z hz => (show planarLap χ z ≤ ‖planarLap χ z‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans ((hm z (subset_closure hz)).trans (le_abs_self _))) hh
    (fun z hz hz' => hf _ hz (hq'.trans (lt_of_not_ge fun h => hz'.ne ((h1 z).mp h))))
    x hx (Function.notMem_support.mp (by rw [hs]; exact not_lt.mpr hx'))
  have hscale : K*(B*q^2)*|M| + 2*ε ≤ (K*|M| + 2)*(B*q^2 + ε) := by
    linarith only [show 0 ≤ B*q^2 by positivity,show 0 ≤ K*|M| * ε by positivity]
  exact h.trans ((mul_le_mul hscale (ht x hx).2.1 (hp x hx).le (by positivity)).trans_eq (by ring))

end SingleControl.Reversal
