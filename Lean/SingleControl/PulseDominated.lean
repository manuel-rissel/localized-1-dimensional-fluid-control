module

public import SingleControl.PulseWeakPoisson
import Mathlib.Tactic.Linarith

/-!
# Measurable packets under a continuous majorant

An instantaneous transport with zero extension may introduce a jump.
We clip a dense sequence of smooth scalar data at the two continuous
envelopes and transfer the estimates by strong L² convergence.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {L δ ρ C K : ℝ} {A E Γ : Set Plane} {f : Frame L} {p : Plane → ℝ}

private lemma clipping (b x y : ℝ) (hb : |y| ≤ |b|) :
    |max (-|b|) (min |b| x)-y| ≤ |x-y| := by
  rw [abs_le] at hb
  rcases le_total x (-|b|) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    rw [abs_of_nonpos (by linarith : -|b|-y ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  · rw [max_eq_right (le_min (neg_le_self (abs_nonneg _)) h)]
    rcases le_total |b| x with h'|h'
    · rw [min_eq_left h',abs_of_nonneg (by linarith : 0 ≤ |b|-y),
        abs_of_nonneg (by linarith : 0 ≤ x-y)]
      linarith
    · rw [min_eq_right h']

namespace Envelope
variable (hp : Envelope f A E δ ρ K p)
include hp

theorem dominated_sequence (T : Tube f A E δ) (z : Scalar (interior A))
    (hz : ∀ᵐ x ∂volume.restrict (interior A), |z x| ≤ |p x|) :
    ∃ w : ℕ → Scalar (interior A), Tendsto w atTop (𝓝 z) ∧
      ∀ n : ℕ, ∃ q : Plane → ℝ, ∃ hq : Envelope f A E δ ρ K q,
        w n = scalar T.compact hq.cont := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp ((testSpace_dense isOpen_interior) z)
  choose g hg using hv
  let a := fun n => representative (interior A) (g n)
  have ha (n) := representative_represents (g n)
  let q := fun n x => max (-|p x|) (min |p x| (a n x))
  have hc (n) : ContinuousOn (q n) A :=
    hp.cont.abs.neg.sup (hp.cont.abs.inf (ha n).1.continuous.continuousOn)
  have hq (n) (x) : |q n x| ≤ |p x| :=
    abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩
  have he (n) : Envelope f A E δ ρ K (q n) :=
    ⟨hp.pos,hp.nn,hc n,fun s d hd => (hq n _).trans (hp.collar s d hd),
      fun x hx => (hq n x).trans (hp.core x hx)⟩
  refine ⟨fun n => scalar T.compact (hc n),?_,fun n => ⟨q n,he n,rfl⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  apply Lp.norm_le_norm_of_ae_le
  have hv' : a n =ᵐ[volume.restrict (interior A)] ⇑(v n) := by
    rw [← hg n]
    exact (ha n).2.2.2
  filter_upwards [hz,hv',scalar_ae T.compact (hc n),
    Lp.coeFn_sub (scalar T.compact (hc n)) z,Lp.coeFn_sub (v n) z] with x hx ha' hq' hw hz'
  simp only [hw,hz',Pi.sub_apply,hq',← ha',Real.norm_eq_abs]
  exact clipping _ _ _ hx

end Envelope

theorem Tube.dominated_bounds (T : Tube f A E δ) (dom : Domain (interior A) Γ)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p : Plane → ℝ,
      Envelope f A E δ ρ K p → ∀ z : Scalar (interior A),
      (∀ᵐ x ∂volume.restrict (interior A), |z x| ≤ |p x|) → PhysicalBounds dom ρ C z := by
  obtain ⟨C,hC,h⟩ := T.physical_bounds dom K hK
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with ρ he
  intro p hp z hz
  obtain ⟨w,ht,hw⟩ := hp.dominated_sequence T z hz
  refine PhysicalBounds.limit ht (fun n => ?_)
  obtain ⟨q,hq,hn⟩ := hw n
  rw [hn]
  exact he q hq

end SingleControl.Pulse.Cartesian
