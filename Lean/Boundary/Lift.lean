module

public import Boundary.Stream
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the harmonic lifts

At positive times the given normal trace is the sum of the two fluxes.
Subtracting the irrotational fields with these fluxes leaves a tangent jet
with the original vorticity. Inverting curl gives the velocity decomposition
throughout the control interval, including the reversal.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

/-- The normal trace paired against the boundary restriction of a test. -/
def fluxPair (c : Chart Ω Γ) (a d : ℝ) (q : Plane → ℝ) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 5, q (c.ξ y) * (a • GatePair.P₁ y + d • GatePair.P₂ y).1

theorem integrable_flux (c : Chart Ω Γ) {q : Plane → ℝ} (hq : Continuous q)
    (a d : ℝ) : IntegrableOn
      (fun y => q (c.ξ y) * (a • GatePair.P₁ y + d • GatePair.P₂ y).1) (Ioo (0 : ℝ) 5) := by
  apply Integrable.integrableOn
  have hs : Icc (1 : ℝ) 4 ⊆ Ioo 0 5 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h₁ : ContinuousOn (q ∘ c.ξ) (Icc 1 4) :=
    hq.comp_continuousOn (c.smooth.continuousOn.mono hs)
  have h₂ : Continuous (fun y => (a • GatePair.P₁ y + d • GatePair.P₂ y).1) :=
    ((GatePair.P₁_smooth.continuous.const_smul a).add
      (GatePair.P₂_smooth.continuous.const_smul d)).fst
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    (ContinuousOn.integrableOn_compact isCompact_Icc (h₁.mul h₂.continuousOn))
  intro y hy
  have hf := GatePair.f_off y (fun h => hy ⟨h.1.le, by linarith [h.2]⟩)
  have hg := GatePair.g_off y (fun h => hy ⟨by linarith [h.1], h.2.le⟩)
  simp [GatePair.P₁, GatePair.P₂_off y (fun h => hy ⟨h.1.le,by linarith [h.2]⟩)
    (fun h => hy ⟨by linarith [h.1], h.2.le⟩), hf, hg]

theorem fluxPair_split (c : Chart Ω Γ) {q : Plane → ℝ} (hq : Continuous q)
    (a d : ℝ) : fluxPair c a d q = a * fluxPair c 1 0 q + d * fluxPair c 0 1 q := by
  unfold fluxPair
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_flux c hq 1 0).const_mul a)
      ((integrable_flux c hq 0 1).const_mul d)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [one_smul, zero_smul, add_zero, zero_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

theorem NormalTrace.pair {a d : ℝ} {u : H Ω} (h : NormalTrace c a d u)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hk : HasCompactSupport q) :
    ⟪gradTest Ω q hq hk, u⟫_ℝ = fluxPair c a d q := by
  rw [gradTest, inner_ofTest]
  exact h q hq hk

/-- Neumann lifts of the two fixed fluxes. The velocity identities only need
their normal traces and vanishing curls. -/
structure Lifts (c : Chart Ω Γ) where
  first : H1 Ω
  second : H1 Ω
  normal_first : NormalTrace c 1 0 (first.val 0)
  normal_second : NormalTrace c 0 1 (second.val 0)
  curl_first : curlJet Ω first.val = 0
  curl_second : curlJet Ω second.val = 0

theorem Lifts.tangent_remainder (l : Lifts c) {a d : ℝ} {u : H Ω}
    (h : NormalTrace c a d u) :
    u - (a • l.first.val 0 + d • l.second.val 0) ∈ Solenoidal Ω := by
  intro q hq hk
  rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
    h.pair q hq hk, l.normal_first.pair q hq hk, l.normal_second.pair q hq hk,
    fluxPair_split c hq.continuous a d, sub_self]

/-- The stream-function representation with both control amplitudes present.
The body force F in the solution is unrestricted by this identity. -/
theorem Solution.with_lifts {ν b : ℝ} {F : ℝ → H Ω} {α β : ℝ → ℝ}
    (s : Solution c ν b F α β) (hc : Function.Bijective (Spatial.curl Ω)) (l : Lifts c)
    {t : ℝ} (ht : t ∈ Ioc 0 b) :
    s.U t = α t • l.first.val 0 + β t • l.second.val 0 + val Ω (reconstruction hc (s.ω t)) := by
  have hn := s.normal t ⟨ht.1.le, ht.2⟩
  rw [← s.value t ht] at hn
  let z : X Ω :=
    ⟨(s.u t).val - (α t • l.first.val + β t • l.second.val),
      (H1 Ω).sub_mem (s.u t).property ((H1 Ω).add_mem
        ((H1 Ω).smul_mem _ l.first.property) ((H1 Ω).smul_mem _ l.second.property)),
      l.tangent_remainder hn⟩
  have hz : Spatial.curl Ω z = s.ω t := by
    change curlJet Ω ((s.u t).val - (α t • l.first.val + β t • l.second.val)) = _
    rw [map_sub, map_add, map_smul, map_smul, l.curl_first, l.curl_second, smul_zero, smul_zero,
      add_zero, sub_zero]
    exact (isCurl_iff _ _).mp (s.curl t ht)
  rw [← hz, reconstruction_curl, ← s.value t ht]
  exact (add_sub_cancel _ _).symm

end LocalizedBoundary.Spatial
