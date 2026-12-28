module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalDriftLipschitz

@[expose] public section

/-!
# Continuity of the actual smooth Navier--Stokes right-hand side

The physical drift is continuous from H^(m+2) to H^m on each smooth curve.
This follows from its proved local Lipschitz estimate and a local bound
obtained from continuity of that curve. No continuity of a time derivative
is assumed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSmoothRhsContinuity

open Set Filter RealSmoothSobolev TorusSobolev PhysicalDriftLipschitz
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem free_continuousWithinAt {α : Type*} [TopologicalSpace α]
    (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (u : α → SmoothField) {A : Set α} {x : α}
    (hu : ContinuousWithinAt (fun q => realize (m + 2) (u q)) A x) :
    ContinuousWithinAt (fun q => SmoothFreeEvolution.rhs m ν (u q)) A x := by
  let M : ℝ := ‖realize (m + 2) (u x)‖ + 1
  have hM : ‖realize (m + 2) (u x)‖ ≤ M := by dsimp only [M]; linarith
  have hb : ∀ᶠ q in 𝓝[A] x, ‖realize (m + 2) (u q)‖ ≤ M := by
    have h := hu.norm.eventually (gt_mem_nhds
      (show ‖realize (m + 2) (u x)‖ < M by dsimp only [M]; linarith))
    exact h.mono (fun _ hq => hq.le)
  have hd : Tendsto (fun q => ‖realize (m + 2) (u q - u x)‖) (𝓝[A] x) (𝓝 0) := by
    simpa only [map_sub, sub_self, norm_zero] using (hu.sub_const (realize (m + 2) (u x))).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (hb.mono (fun q hq => rhs_sub_norm_le m hν (u q) (u x) hq hM))
  simpa only [mul_zero] using tendsto_const_nhds.mul hd

theorem free_continuousOn {α : Type*} [TopologicalSpace α]
    (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (u : α → SmoothField) {A : Set α}
    (hu : ContinuousOn (fun q => realize (m + 2) (u q)) A) :
    ContinuousOn (fun q => SmoothFreeEvolution.rhs m ν (u q)) A :=
  fun x hx => free_continuousWithinAt m hν u (hu x hx)

theorem forced_continuousOn {α : Type*} [TopologicalSpace α]
    (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (u f : α → SmoothField) {A : Set α}
    (hu : ContinuousOn (fun q => realize (m + 2) (u q)) A)
    (hf : ContinuousOn (fun q => realize m (f q)) A) :
    ContinuousOn (fun q => PhysicalControlReachability.rhs m ν (u q) (f q)) A := by
  have hproj := (projection (m : ℝ)).continuous.comp_continuousOn hf
  have h := (free_continuousOn m hν u hu).add hproj
  change ContinuousOn (fun q => SmoothFreeEvolution.rhs m ν (u q) +
    projection (m : ℝ) (realize m (f q))) A at h
  simpa only [forced_rhs_eq] using h

end FlowAnalysis.PhysicalSmoothRhsContinuity
