module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothSobolevLimit
public import FlowAnalysis.WeakSolenoidalCharacterization
public import FlowAnalysis.PhysicalPhaseSpace

@[expose] public section

/-! The smooth limit retains the actual physical divergence constraint. -/

noncomputable section

namespace FlowAnalysis.SmoothSobolevLimit

open Set Filter TorusFourier TorusSobolev RealSmoothSobolev SobolevSmoothReconstruction
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
attribute [local instance] fastT2

theorem divergence_zero_of_leray (v : SmoothField)
    (hv : leray (realize 0 v).val = (realize 0 v).val) :
    ∀ p, PhysicalStress.divergence (v : (ℝ × ℝ) → ℝ × ℝ) p = 0 :=
  PhysicalPhaseSpace.divergence_zero_of_projection_realize 0 v (Subtype.ext hv)

/-- The constraint passes through actual L2 convergence, before any
pointwise derivative statement is asserted for the smooth limit. -/
theorem divergence_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → SmoothField) (v : SmoothField)
    (hu : Tendsto (fun n => (realize 0 (u n)).val) l (𝓝 (realize 0 v).val))
    (hdiv : ∀ᶠ n in l, ∀ p, PhysicalStress.divergence (u n : (ℝ × ℝ) → ℝ × ℝ) p = 0) :
    ∀ p, PhysicalStress.divergence (v : (ℝ × ℝ) → ℝ × ℝ) p = 0 := by
  apply divergence_zero_of_leray
  have hp := leray.continuous.tendsto (realize 0 v).val |>.comp hu
  have hfix : ∀ᶠ n in l, leray (realize 0 (u n)).val = (realize 0 (u n)).val := by
    filter_upwards [hdiv] with n hn
    exact TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero
      (u n) (smooth _) (periodic _) hn
  exact tendsto_nhds_unique (hp.congr' hfix) hu

theorem divergence_of_uniform_limit {α : Type*} {A : Set α}
    (u : ℕ → α → SmoothField) (v : α → SmoothField)
    (hu : TendstoUniformlyOn (fun n x => realize 0 (u n x))
      (fun x => realize 0 (v x)) atTop A)
    (hdiv : ∀ n x, x ∈ A → ∀ p,
      PhysicalStress.divergence (u n x : (ℝ × ℝ) → ℝ × ℝ) p = 0) :
    ∀ x, x ∈ A → ∀ p, PhysicalStress.divergence (v x : (ℝ × ℝ) → ℝ × ℝ) p = 0 := by
  intro x hx
  apply divergence_of_tendsto (l := atTop) (fun n => u n x) (v x)
  · exact ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.tendsto _).comp
      (hu.tendsto_at hx)
  · exact Eventually.of_forall (fun n => hdiv n x hx)

end FlowAnalysis.SmoothSobolevLimit
