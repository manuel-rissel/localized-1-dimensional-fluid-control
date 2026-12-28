module

public import SingleControl.PulseReconstruction
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximation preserving the packet majorant

For each fixed radius, approximate continuously up to the wall, with
error below the smallest exponential majorant on the region. This
increases the coefficient by one, uniformly over all positive radii.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {L δ ρ K ε : ℝ} {A E : Set Plane} {f : Frame L} {p q : Plane → ℝ}

lemma scalar_sub (ha : IsCompact A) (hp : ContinuousOn p A) (hq : ContinuousOn q A) :
    scalar ha hp - scalar ha hq = scalar ha (hp.sub hq) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (scalar ha hp) (scalar ha hq),scalar_ae ha hp,
    scalar_ae ha hq,scalar_ae ha (hp.sub hq)] with x h h₁ h₂ h₃
  simp only [h,Pi.sub_apply,h₁,h₂,h₃]

theorem smooth_approx (ha : IsCompact A) (hp : ContinuousOn p A) (hε : 0 < ε) :
    ∃ q : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧ ∀ x ∈ A, |q x-p x| ≤ ε := by
  let u : C(A,ℝ) := ⟨A.domRestrict p,continuousOn_iff_continuous_domRestrict.mp hp⟩
  obtain ⟨g,hg⟩ := u.exists_extension' ha.isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨q,hq,h,_⟩ := g.continuous.exists_contDiff_approx ⊤
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨q,hq,fun x hx => ?_⟩
  have he : g x = p x := congrFun hg ⟨x,hx⟩
  rw [← he,← Real.dist_eq]
  exact (h x).le

namespace Envelope
variable (hp : Envelope f A E δ ρ K p)
include hp

lemma perturb (T : Tube f A E δ) (hq : ContinuousOn q A)
    (he : ∀ x ∈ A, |q x-p x| ≤ exp (-(δ/ρ))/ρ) :
    Envelope f A E δ ρ (K+1) q := by
  have hr := hp.pos
  have hK := hp.nn
  have h (x : Plane) (hx : x ∈ A) {d : ℝ} (hd : d ≤ δ)
      (h' : |p x| ≤ K*exp (-(d/ρ))/ρ) : |q x| ≤ (K+1)*exp (-(d/ρ))/ρ := by
    have hh : exp (-(δ/ρ))/ρ ≤ exp (-(d/ρ))/ρ := div_le_div_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hd hr.le))) hr.le
    rw [add_mul,one_mul,add_div,add_comm]
    have hq' : |q x| ≤ |q x-p x|+|p x| := by simpa using abs_add_le (q x-p x) (p x)
    exact hq'.trans (add_le_add ((he x hx).trans hh) h')
  refine ⟨hr,by positivity,hq,?_,?_⟩
  · intro s d hd
    exact h _ (T.chart_mem s ⟨hd.1,by linarith [hd.1,hd.2]⟩) hd.2 (hp.collar s d hd)
  · intro x hx
    exact h x (T.core_subset hx) le_rfl (hp.core x hx)

theorem smooth_sequence (T : Tube f A E δ) :
    ∃ z : ℕ → Scalar (interior A),
      Tendsto z atTop (𝓝 (scalar T.compact hp.cont)) ∧
      ∀ n : ℕ, ∃ q : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
        Envelope f A E δ ρ (K+1) q ∧ ⇑(z n) =ᵐ[volume.restrict (interior A)] q := by
  let ε := fun n : ℕ => min (exp (-(δ/ρ))/ρ) (1/((n:ℝ)+1))
  have hr := hp.pos
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose q hq he using fun n => smooth_approx T.compact hp.cont (hε n)
  have hc (n) := (hq n).continuous.continuousOn (s := A)
  refine ⟨fun n => scalar T.compact (hc n),?_,fun n => ⟨q n,hq n,?_,scalar_ae _ _⟩⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    let R := √(volume.real (interior A))
    have ht : Tendsto (fun n : ℕ => (1/((n:ℝ)+1))*R) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const R
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [scalar_sub,scalar_norm]
    exact potential_bound T.compact (by positivity)
      (fun x hx => (he n x hx).trans (min_le_right _ _))
  · exact hp.perturb T (hc n) (fun x hx => (he n x hx).trans (min_le_left _ _))

end Envelope
end SingleControl.Pulse.Cartesian
