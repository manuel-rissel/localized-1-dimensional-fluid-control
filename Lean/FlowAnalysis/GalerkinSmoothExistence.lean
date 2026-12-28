module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinSmoothBounds
public import FlowAnalysis.FourierGalerkinResidualBounds
public import FlowAnalysis.FourierCutoffExhaustion
public import FlowAnalysis.SmoothEvolutionLimit
public import FlowAnalysis.SmoothLimitDivergence

@[expose] public section

/-! Global-on-finite-interval smooth two-dimensional Navier--Stokes existence. -/

noncomputable section

namespace FlowAnalysis.GalerkinSmoothExistence

open Set Filter FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open FourierGalerkinSmoothBounds FourierGalerkinResidual FourierGalerkinResidualBounds
open PhysicalSobolevLowering SobolevFourierTail
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
attribute [local instance] FourierGalerkinSobolevBase.fastModule
  FourierGalerkinSobolevBase.fastNormed FourierGalerkinSobolevBase.fastMulAction
  FourierGalerkinSobolevBase.fastDistribMulAction

set_option maxHeartbeats 800000 in
/-- Genuine smooth evolution on any prescribed finite time interval. The
solutions are constructed by the true Galerkin ODE, its dimension-independent
estimates, the actual residual equation, and complete Sobolev limits. -/
theorem exists_smooth_solution_with_limit {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (f : ℝ → SmoothField) (hf : ∀ m, Continuous (fun t => realize m (f t)))
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0) :
    ∃ w : ℝ → SmoothField, w 0 = v ∧
      (∀ t ∈ Icc 0 T, ∀ p, PhysicalStress.divergence (w t : ℝ × ℝ → ℝ × ℝ) p = 0) ∧
      (∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => realize m (w s))
        (PhysicalControlReachability.rhs m ν (w t) (f t)) (Icc 0 T) t) ∧
      ∃ u : ∀ N, ℝ → Space (box N),
        (∀ N, u N 0 = initialState (box N) v) ∧
        (∀ N, FourierGalerkinUniformBounds.Solves ν f 0 T (box N) (u N)) ∧
        ∀ m : ℕ, TendstoUniformlyOn
          (fun N t => realize m (field (box N) (u N t)))
          (fun t => realize m (w t)) atTop (Icc 0 T) := by
  classical
  obtain ⟨U, hU₀, hUeq, hUbound⟩ := exists_family hν hT.le f hf v hv
  let u (N : ℕ) : ℝ → Space (box N) := U (box N)
  let V (N : ℕ) (t : ℝ) : SmoothField := field (box N) (u N t)
  let F (N : ℕ) (t : ℝ) : SmoothField := f t + residual (box N) (u N t) (f t)
  have hueq (N : ℕ) := hUeq (box N)
  have hubound (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ N t, t ∈ Icc 0 T → ‖realize m (V N t)‖ ≤ K := by
    obtain ⟨K, hK, hb⟩ := hUbound m
    exact ⟨K, hK, fun N t ht => hb (box N) t ht⟩
  have hinitial (m : ℕ) : Tendsto (fun N => realize m (V N 0)) atTop (𝓝 (realize m v)) := by
    have hr := RealSobolevReality.realize_isReal m v
    have hp : leray (realize m v).val = (realize m v).val :=
      congrArg Subtype.val (PhysicalPhaseSpace.projection_realize m v hv)
    have h := (project_tendsto m (realize m v) hr hp).comp box_tendsto
    simpa only [V, u, hU₀, initialState, realize_underlying, Function.comp_def] using h
  have hinitial₀ : Tendsto (fun N => (u N 0).val) atTop (𝓝 (realize 0 v).val) := by
    have h := underlyingZero.continuous.tendsto (realize 0 v) |>.comp (hinitial 0)
    change Tendsto (fun N => (realize 0 (V N 0)).val) atTop (𝓝 (realize 0 v).val) at h
    simpa only [V, field_underlying] using h
  obtain ⟨K₃, hK₃, hB₃⟩ := hubound 3
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    (hf 1).continuousOn
  have hlow₀ := uniform_cauchy hν.le hT.le hK₃ u f hueq hB₃ hM₁ hinitial₀.cauchySeq
  have hlow : UniformCauchySeqOn (fun N t => (realize 0 (V N t)).val) atTop (Icc 0 T) := by
    simpa only [V, field_underlying] using hlow₀
  have hforce (m : ℕ) : TendstoUniformlyOn (fun N t => realize m (F N t))
      (fun t => realize m (f t)) atTop (Icc 0 T) := by
    obtain ⟨K, _, hK⟩ := hubound (m + 3)
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
      (hf (m + 1)).continuousOn
    exact force_tendstoUniformlyOn m u f hK hM
  have hphysical (N m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => realize m (V N s))
        (PhysicalControlReachability.rhs m ν (V N t) (F N t)) (Icc 0 T) t :=
    hasDerivWithinAt_physical (box N) m ν f (hueq N t ht)
  have hcont (N m : ℕ) : ContinuousOn
      (fun t => PhysicalControlReachability.rhs m ν (V N t) (F N t)) (Icc 0 T) :=
    continuousOn_physicalRhs (box N) m ν f
      (underlyingZero.continuous.comp (hf 0)).continuousOn (hueq N)
  obtain ⟨w, hwlim, hweq⟩ := SmoothEvolutionLimit.exists_solution_limit hν.le hT.le
    V F f hlow hubound hforce hphysical hcont
  refine ⟨w, ?_, ?_, hweq, u, fun N => hU₀ (box N), hueq, hwlim⟩
  · apply realize_injective 0
    exact tendsto_nhds_unique ((hwlim 0).tendsto_at ⟨le_rfl, hT.le⟩) (hinitial 0)
  · exact SmoothSobolevLimit.divergence_of_uniform_limit V w (hwlim 0)
      (fun N t _ => field_divergence (box N) (u N t))

/-- The finite-interval existence statement used by the global gluing
construction, with every PDE existence and regularity premise discharged. -/
theorem exists_smooth_solution {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (f : ℝ → SmoothField) (hf : ∀ m, Continuous (fun t => realize m (f t)))
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0) :
    ∃ w : ℝ → SmoothField, w 0 = v ∧
      (∀ t ∈ Icc 0 T, ∀ p, PhysicalStress.divergence (w t : ℝ × ℝ → ℝ × ℝ) p = 0) ∧
      ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => realize m (w s))
        (PhysicalControlReachability.rhs m ν (w t) (f t)) (Icc 0 T) t := by
  obtain ⟨w, hi, hd, he, _⟩ := exists_smooth_solution_with_limit hν hT f hf v hv
  exact ⟨w, hi, hd, he⟩

end FlowAnalysis.GalerkinSmoothExistence
