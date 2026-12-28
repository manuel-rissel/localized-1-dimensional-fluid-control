module
public import Boundary.DriftRemainder
public import Boundary.GradientResidual

/-!
# Comparison estimates along a prescribed controlled solution

For each positive scale the velocity and both auxiliary solutions have
already been constructed. The only input to this step is a set of
inequalities. The error due to the initial curl and the given force
is bounded by the gradient estimate for the homogeneous trace problem.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {ν b S : ℝ} {F : ℝ → H Ω}

/-- Local drift inequality, reversal estimate and comparison along the
limiting characteristics. The function m bounds the velocity obtained
by inverting the curl of the homogeneous trace component. -/
def ComparisonBounds (S : ℝ) (m : ℝ → ℝ → ℝ) (v : ℝ → ℝ → Scalar Ω)
    (err : ℝ → ℝ) : Prop :=
  ∃ (C R c M : ℝ) (β : ℝ → ℝ) (e : ℝ → ℝ → ℝ),
    0 ≤ C ∧ 0 < R ∧ 0 < c ∧ 0 ≤ M ∧
    (∀ᶠ δ in 𝓝[>] 0, IntegrableOn (e δ) (Icc 0 S) ∧
      0 ≤ᵐ[volume.restrict (Icc 0 S)] e δ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), accumulated (e δ) t + fourthRoot δ < R →
        e δ t ≤ C * (accumulated (e δ) t + fourthRoot δ) +
          (C * (δ * (1 + m δ t)) + M * Real.exp (-c / Real.sqrt δ))) ∧
    (∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + fourthRoot δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) ∧
    ∀ η : ℝ, 0 < η → ∃ (A : ℝ) (w : ℝ → ℝ × ℝ → ℝ),
      (∀ᶠ δ in 𝓝[>] 0, AEStronglyMeasurable (w δ) (volume.restrict Ω)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict Ω, |w δ x| ≤ A) ∧
      (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
        ∀ᵐ x ∂volume.restrict Ω, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℝ, 0 < d ∧
          ∀ᶠ n in atTop, accumulated (e (u n)) S < d →
            |w (u n) x| ≤ ρ + A * Real.exp (-d / u n)) ∧
      ∀ᶠ δ in 𝓝[>] 0, err δ ≤ η + C * (‖v δ S‖ + δ⁻¹ * β δ) +
        C * Real.sqrt (∫ x in Ω, (w δ x)^2)

theorem comparison_tube {a d : ℝ → ℝ → ℝ} {u : ℝ → H Ω} {y : ℝ → X Ω}
    {z v : ℝ → ℝ → Scalar Ω} {err : ℝ → ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hb : 0 < b)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hy : Tendsto (fun δ : ℝ => curl Ω (y (b-δ*S))) (𝓝[>] 0) (𝓝 (curl Ω (y b))))
    (he : ∀ᶠ δ in 𝓝[>] (0:ℝ), Matched l ν b S δ F (y (b-δ*S)) (a δ) (d δ)
      (u δ) (z δ) (v δ))
    (comp : ∀ m : ℝ → ℝ → ℝ,
      (∀ᶠ δ in 𝓝[>] (0:ℝ), CurlBound w.mean.dom S (z δ) (m δ)) →
      ComparisonBounds S m v err) :
    TubeBounds Ω ν b S F err := by
  obtain ⟨B,m,hm⟩ := matched_energy hν hS hb hf hy he
  obtain ⟨C,R,c,M,β,e,hC,hR,hc,hM,hl,ht,hend⟩ := comp m (hm.mono fun _ h => h.1)
  let g (δ t : ℝ) := C * (δ * (1 + m δ t)) + M * Real.exp (-c / Real.sqrt δ)
  have hg : ∀ᶠ δ in 𝓝[>] (0:ℝ), LayerEstimate S C R (fourthRoot δ) (e δ) (g δ) := by
    filter_upwards [hm,hl,self_mem_nhdsWithin] with δ h hlocal hp
    have hδ : 0 < δ := hp
    refine ⟨by unfold fourthRoot; positivity, hlocal.1, ?_, hlocal.2.1, ?_, hlocal.2.2⟩
    · exact (((integrableOn_const (measure_Icc_lt_top (a := (0:ℝ)) (b := S)).ne).add
        (h.1.1.integrable (by norm_num))).const_mul δ |>.const_mul C).add
        (integrableOn_const (measure_Icc_lt_top (a := (0:ℝ)) (b := S)).ne)
    · filter_upwards [h.1.2] with t ht'
      have hn := ht'.1
      change 0 ≤ C * (δ * (1 + m δ t)) + M * Real.exp (-c / Real.sqrt δ)
      positivity
  refine ⟨C,R,c,M,fourthRoot,β,fun δ => ‖v δ S‖,e,g,hC,hR,hc,fourthRoot_small,?_,hg,ht,
    hm.mono (fun _ h => ⟨norm_nonneg _,h.2.2⟩),hend⟩
  refine gradient_residual_limit (a := m) (B := B) (M := M) hS.le hC hc ?_ ?_
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)
  · filter_upwards [hg] with δ h
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr h.int_g,h.g_nonneg⟩
  filter_upwards [hm] with δ h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr
    (h.1.1.integrable (by norm_num)),?_,h.2.1⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr
    ((memLp_two_iff_integrable_sq h.1.1.aestronglyMeasurable).mp h.1.1)

end LocalizedBoundary
