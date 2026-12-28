module
public import SingleControl.PeriodicBalanceSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Energy identity for scalar weak derivatives on the essential range -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {A : ℝ → ℝ} {G : ℝ → V1 → ℝ} {z : ℝ → L2}
    {y : ℝ → V1} {ε b : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) b)

theorem one_sided {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl : l ≤ 𝓝[≠] 0) (hε : ε = 1 ∨ ε = -1) (hsign : ∀ᶠ h in l, 0 < ε*h)
    (hb : 0 ≤ b) (hz : Continuous z)
    (ha : Integrable (fun t => A t ^ 2))
    (hg : ∀ v, Integrable (fun t => G t v))
    (hm : ∀ t v, |G t v| ≤ A t * ‖v.val‖)
    (hy : Integrable (fun t => ‖(y t).val‖^2) μ)
    (hv : Integrable (fun t => G t (y t)) μ)
    (hp : ∀ᵐ t ∂μ, frozenTest z G t (y t))
    (hd : ∀ᵐ t ∂μ, HasDerivAt (primitiveAt (fun s => G s (y t))) (G t (y t)) t) :
    ε * 2 * (∫ r in (0:ℝ)..b, G r (y r)) ≤ ε * (‖z b‖^2 - ‖z 0‖^2) := by
  let q (t : ℝ) := primitiveAt (fun r => A r ^ 2) t + ε * ‖z t‖^2
  have hq : Continuous q := (intervalIntegral.continuous_primitive
    (fun _ _ => ha.intervalIntegrable) 0).add (continuous_const.mul (hz.norm.pow 2))
  have hi := hv.const_mul (ε*2)
  have hs : (∫ t in (0:ℝ)..b, A t ^ 2 + ε*2*G t (y t)) ≤ q b - q 0 := by
    apply LocalizedBoundary.EnergyChain.integrate_support hl hb hq (ha.integrableOn.add hi) hy
    · filter_upwards [hsign] with h hh
      filter_upwards [hp] with t ht
      exact (frozen_lower ha hg hm hε (y t) t (right_ne_zero_of_mul hh.ne')).trans
        (frozen_le A ht hh)
    · filter_upwards [hp,hd,ae_restrict_of_ae
        (LocallyIntegrable.ae_hasDerivAt_integral ha.locallyIntegrable)] with t ht hd' hk
      exact ⟨frozen A G ε (y t),(hk 0).add (hd'.const_mul _),
        hsign.mono fun _ hh => frozen_le A ht hh⟩
  have hvi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hi
  unfold q primitiveAt at hs
  rw [intervalIntegral.integral_add ha.intervalIntegrable hvi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_same] at hs
  linarith

theorem chain (hb : 0 ≤ b) (hz : Continuous z)
    (ha : Integrable A) (ha' : Integrable (fun t => A t ^ 2))
    (hg : ∀ v, Integrable (fun t => G t v))
    (hm : ∀ t v, |G t v| ≤ A t * ‖v.val‖)
    (he : ∀ t v w, |G t v - G t w| ≤ A t * dist v w)
    (hy : Integrable (fun t => ‖(y t).val‖^2) μ)
    (hv : Integrable (fun t => G t (y t)) μ)
    (hp : ∀ᵐ t ∂μ, frozenTest z G t (y t))
    (hD : ∃ D : Set V1, D.Countable ∧ ∀ᵐ t ∂μ, y t ∈ closure D) :
    ‖z b‖^2 - ‖z 0‖^2 = 2 * (∫ r in (0:ℝ)..b, G r (y r)) := by
  obtain ⟨D,hc,hD⟩ := hD
  have hd : ∀ᵐ t ∂μ, HasDerivAt (primitiveAt (fun s => G s (y t))) (G t (y t)) t := by
    filter_upwards [hD,ae_restrict_of_ae (simultaneous hg ha (.of_forall he) hc)] with t ht hs
    exact hs (y t) ht
  have hr : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < 1*h := by simpa using
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin)
  have hl : ∀ᶠ h : ℝ in 𝓝[<] 0, 0 < (-1)*h := by simpa using
    (show ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 from self_mem_nhdsWithin)
  linarith only [one_sided (nhdsGT_le_nhdsNE 0) (.inl rfl) hr hb hz ha' hg hm hy hv hp hd,
    one_sided (nhdsLT_le_nhdsNE 0) (.inr rfl) hl hb hz ha' hg hm hy hv hp hd]

end SingleControl.PeriodicBalance
