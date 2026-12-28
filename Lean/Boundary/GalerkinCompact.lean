module

public import Boundary.GalerkinTail

/-!
# Space-time compactness from compact scalar coefficients

The same finite set of modes controls the spatial tail at every time.
Its error in space-time L² is therefore bounded by the space-time curl
norm times the chosen tolerance. For a fixed finite set the coefficients
alone determine convergence. Countability then allows one subsequence for
all modes when the scalar coefficient families are relatively compact.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open Spatial Set Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane} {μ : Measure ℝ}
set_option maxHeartbeats 750000

namespace Spatial.DirichletModes

variable (m : DirichletModes Ω)

/-- One scalar coefficient as an L² function of time. -/
def timeCoefficient (i : m.ι) (u : Lp (X Ω) 2 μ) : Lp ℝ 2 μ :=
  (innerSL ℝ (m.velocity i).val).compLpL 2 μ ((val Ω).compLpL 2 μ u)

/-- Reconstruct a single summand from its time coefficient. -/
def timeMode (i : m.ι) : Lp ℝ 2 μ →L[ℝ] Lp (H Ω) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (m.velocity i).val).compLpL 2 μ

/-- A finite sum of modes with their time-dependent coefficients. -/
def timeProjection (s : Finset m.ι) (u : Lp (X Ω) 2 μ) : Lp (H Ω) 2 μ :=
  ∑ i ∈ s, m.timeMode i (m.timeCoefficient i u)

theorem timeProjection_ae (s : Finset m.ι) (u : Lp (X Ω) 2 μ) :
    ∀ᵐ t ∂μ, m.timeProjection s u t = m.velocityProjection s (val Ω (u t)) := by
  have hi (i : m.ι) : ∀ᵐ t ∂μ, m.timeMode i (m.timeCoefficient i u) t =
      ⟪(m.velocity i).val,val Ω (u t)⟫_ℝ • (m.velocity i).val := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (m.velocity i).val).coeFn_compLpL
      (m.timeCoefficient i u), (innerSL ℝ (m.velocity i).val).coeFn_compLpL
        ((val Ω).compLpL 2 μ u), (val Ω).coeFn_compLpL u] with t ht ht' ht''
    unfold timeMode
    rw [ht,timeCoefficient,ht',ht'']
    rfl
  filter_upwards [Lp.coeFn_finsetSum s (fun i => m.timeMode i (m.timeCoefficient i u)),
    s.eventually_all.mpr (fun i _ => hi i)] with t ht hv
  rw [timeProjection,ht,Finset.sum_apply,m.velocityProjection_apply]
  exact Finset.sum_congr rfl hv

theorem timeProjection_bound (s : Finset m.ι) {δ : ℝ}
    (hs : ∀ v : X Ω, ‖val Ω v - m.velocityProjection s (val Ω v)‖ ≤ δ * ‖curl Ω v‖)
    (u : Lp (X Ω) 2 μ) :
    dist ((val Ω).compLpL 2 μ u) (m.timeProjection s u) ≤ δ * ‖(curl Ω).compLpL 2 μ u‖ := by
  rw [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub ((val Ω).compLpL 2 μ u) (m.timeProjection s u),
    (val Ω).coeFn_compLpL u, m.timeProjection_ae s u, (curl Ω).coeFn_compLpL u]
    with t ht hv hp hc
  rw [ht, Pi.sub_apply, hv, hp, hc]
  exact hs (u t)

theorem timeProjection_cauchy (s : Finset m.ι) (u : ℕ → Lp (X Ω) 2 μ)
    (hc : ∀ i, CauchySeq (fun n => m.timeCoefficient i (u n))) :
    CauchySeq (fun n => m.timeProjection s (u n)) := by
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hc i)
  have ht (i : m.ι) : Tendsto (fun n => m.timeMode i (m.timeCoefficient i (u n))) atTop
      (𝓝 (m.timeMode i (a i))) :=
    ((m.timeMode i).continuous.tendsto _).comp (ha i)
  exact (tendsto_finsetSum s (fun i _ => ht i)).cauchySeq

end Spatial.DirichletModes

variable (h : Domain Ω Γ) (m : DirichletModes Ω)
include h

/-- A uniform L² bound on curls and Cauchy convergence in L² of
each scalar coefficient give strong convergence of the velocities. -/
theorem Domain.galerkin_convergence (u : ℕ → Lp (X Ω) 2 μ) {M : ℝ}
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M)
    (hc : ∀ i, CauchySeq (fun n => m.timeCoefficient i (u n))) :
    ∃ v : Lp (H Ω) 2 μ, Tendsto (fun n => (val Ω).compLpL 2 μ (u n)) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hM := (norm_nonneg _).trans (hb 0)
  let δ := (ε/3) / (M+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs⟩ := h.galerkin_approximation m δ hd
  have ht (n : ℕ) : dist ((val Ω).compLpL 2 μ (u n)) (m.timeProjection s (u n)) ≤ ε/3 := by
    refine (m.timeProjection_bound s hs (u n)).trans ?_
    calc
      _ ≤ δ * (M+1) := mul_le_mul_of_nonneg_left ((hb n).trans (by linarith)) hd.le
      _ = ε/3 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (m.timeProjection_cauchy s u hc) (ε/3)
    (by positivity)
  refine ⟨N,fun j hj k hk => ?_⟩
  refine (dist_triangle4 _ (m.timeProjection s (u j)) (m.timeProjection s (u k)) _).trans_lt ?_
  have hk' := ht k
  rw [dist_comm] at hk'
  linarith [ht j,hN j hj k hk,hk']

/-- Simultaneous extraction in the countable product of compact coefficient
closures, followed by the uniform spatial estimate. -/
theorem Domain.galerkin_compact (u : ℕ → Lp (X Ω) 2 μ) {M : ℝ}
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M)
    (hc : ∀ i, IsCompact (closure (range (fun n => m.timeCoefficient i (u n))))) :
    ∃ (φ : ℕ → ℕ) (v : Lp (H Ω) 2 μ), StrictMono φ ∧
      Tendsto (fun n => (val Ω).compLpL 2 μ (u (φ n))) atTop (𝓝 v) := by
  have : Countable m.ι := m.countable
  let a (n : ℕ) (i : m.ι) := m.timeCoefficient i (u n)
  have hK : IsCompact {x : m.ι → Lp ℝ 2 μ | ∀ i, x i ∈ closure (range (fun n => a n i))} :=
    isCompact_pi_infinite hc
  obtain ⟨b,_,φ,hφ,ht⟩ := hK.tendsto_subseq (x := a)
    (fun n i => subset_closure (mem_range_self n))
  obtain ⟨v,hv⟩ := h.galerkin_convergence m (u ∘ φ) (fun n => hb (φ n))
    (fun i => (tendsto_pi_nhds.mp ht i).cauchySeq)
  exact ⟨φ,v,hφ,hv⟩

end LocalizedBoundary
