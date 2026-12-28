module
public import SingleControl.SignedTracking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Persistence of clearance up to the first possible contact -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {M : ℝ} {g : Extension.Flow K ψ}
    {B : Extension.Flow (closure Ω) χ}


variable {L : ℝ} {x : Plane}


theorem inlet_closed (c : Arcs Ω Γ) : IsClosed (inlet c) :=
  (isCompact_Icc.image c.smooth.continuous).isClosed

theorem safe_interval (hr : 0 < r)
    (hs : ∀ a : ℝ, |a| ≤ 1 → (∀ b, |b| < |a*(-r)| → B.Φ b x ∉ inlet c) →
      B.Φ (a*(-r)) x ∉ inlet c) :
    ∀ b : ℝ, |b| ≤ r → B.Φ b x ∉ inlet c := by
  intro b hb hi
  let P := Icc (-r) r ∩ (fun s => B.Φ s x) ⁻¹' inlet c
  have hc : IsCompact P := isCompact_Icc.inter_right
    ((inlet_closed c).preimage (B.joint.continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn ⟨b,abs_le.mp hb,hi⟩ continuous_id.abs.continuousOn
  have h₀ : |w| ≤ r := abs_le.mpr hw.1
  have h₁ : |w/(-r)| ≤ 1 := by rw [abs_div,abs_neg,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact h₀
  have h₂ := hs _ h₁
  rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hr.ne')] at h₂
  apply h₂ _ hw.2
  intro s hs' h
  exact hs'.not_ge (hm (show s ∈ P from ⟨abs_le.mp (hs'.le.trans h₀),h⟩))

theorem signed_abs {s : ℝ} (ha : |a| ≤ 1) (hs : s ∈ Ico (0:ℝ) 1) :
    |a*t*s| ≤ |t| := by
  rw [abs_mul,abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right (by positivity) hs.2.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) ha)

theorem tracks_before (dom : Domain Ω Γ)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (he : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (hB : B.Z ∈ SingleControl.Chart.sources Ω (inlet c))
    (hl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖t • g.Z x - t • g.Z y‖ ≤ L * ‖x-y‖)
    (hb : ∀ x ∈ closure Ω, ‖(-r) • B.Z x - t • g.Z x‖ ≤ r*M)
    (hx : x ∈ closure Ω) (hg' : ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (ha : |a| ≤ 1) (hs : ∀ b, |b| < |a*(-r)| → B.Φ b x ∉ inlet c) :
    dist (B.Φ (a*(-r)) x) (g.Φ (a*t) x) ≤ gronwallBound 0 L (r*M) 1 := by
  apply tracking hl hb ha
  · intro s hs'
    by_cases hz : a*(-r) = 0
    · rwa [hz,zero_mul,B.identity]
    apply SingleControl.Chart.invariant B dom hB (inlet_closed c).isOpen_compl
      (disjoint_compl_left.mono_right inter_subset_right) hx
    intro b hb'
    exact hs b (hb'.trans_lt (by
      rw [abs_mul,abs_of_nonneg hs'.1]
      exact mul_lt_of_lt_one_right (abs_pos.mpr hz) hs'.2))
  intro s hs'
  exact SingleControl.Chart.invariant g dom hg (inlet_closed c).isOpen_compl he hx
    (fun b hb' => hg' b (hb'.trans (signed_abs ha hs')))

end SingleControl.Signed
