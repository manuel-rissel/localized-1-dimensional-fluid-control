module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointDualEnergy
public import ControlFoundations.AdjointEvolutionPath
public import ControlFoundations.AdjointReference
public import FlowAnalysis.FlowSobolevGenerator

/-!
# Homogeneous linearized Euler evolution on smooth solenoidal velocities

To differentiate the transpose one needs the generator on the initial
test vector. The mixed convection maps order m + 2 continuously to order m.
Applying this map to the evolution at order m + 2 proves that the time
derivative satisfies the same homogeneous equation. Uniqueness then
identifies the derivative with the solution launched from the initial
generator value. No bounded generator at a fixed order is assumed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionGroup

open Set FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open LinearizedVorticityOperator AdjointEvolution AdjointReference
open AdjointDual DerivativeEnergyNorm

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

theorem S_norm (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖realize m (S Y hY v t)‖ ≤
      (Real.exp (rate m Y * 1) * comparisonConstant m) * ‖realize m v‖ := by
  have h := homogeneous m Y hY ht.1 (by simpa only [sub_zero] using ht.2 : t-0 ≤ 1)
    (S Y hY v) (fun s _ => S_solenoidal Y hY v s)
    (fun s hs => S_hasDerivAt Y hY v hv m s ⟨hs.1,hs.2.trans ht.2⟩)
  rwa [S_initial Y hY v hv] at h

theorem S_unique (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields)
    (W : ℝ → SmoothField) (hi : W 0 = v)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, W s ∈ solenoidalFields)
    (hd : ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun r => realize 0 (W r)) (-interaction 0 Y (W s)) s)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : S Y hY v t = W t := by
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have h := homogeneous 0 Y hY ht.1 (by simpa only [sub_zero] using ht.2 : t-0 ≤ 1)
    (fun s => S Y hY v s - W s)
    (fun s h => solenoidalFields.sub_mem (S_solenoidal Y hY v s) (hs s (sub h)))
    (fun s h => by
      have he : HasDerivAt (fun r => realize 0 (S Y hY v r))
          (-interaction 0 Y (S Y hY v s)) s := S_hasDerivAt Y hY v hv 0 s (sub h)
      simpa only [map_sub,neg_sub,neg_sub_neg] using he.fun_sub (hd s (sub h)))
  rw [S_initial Y hY v hv,hi,sub_self,map_zero,norm_zero,mul_zero] at h
  apply sub_eq_zero.mp
  apply realize_injective 0
  rw [map_zero]
  exact norm_le_zero_iff.mp h

theorem S_add (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (u v : SmoothField) (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    S Y hY (u + v) t = S Y hY u t + S Y hY v t := by
  refine S_unique Y hY _ (solenoidalFields.add_mem hu hv)
    (fun s => S Y hY u s + S Y hY v s) ?_
    (fun s _ => solenoidalFields.add_mem (S_solenoidal _ _ _ s) (S_solenoidal _ _ _ s)) ?_ t ht
  · rw [S_initial _ _ _ hu, S_initial _ _ _ hv]
  intro s hs
  have hd (x : SmoothField) (hx : x ∈ solenoidalFields) :
      HasDerivAt (fun r => realize 0 (S Y hY x r)) (-interaction 0 Y (S Y hY x s)) s :=
    S_hasDerivAt Y hY x hx 0 s hs
  simpa only [map_add,neg_add] using (hd u hu).fun_add (hd v hv)

theorem S_smul (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (c : ℝ) (v : SmoothField) (hv : v ∈ solenoidalFields)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    S Y hY (c • v) t = c • S Y hY v t := by
  refine S_unique Y hY _ (solenoidalFields.smul_mem c hv)
    (fun s => c • S Y hY v s) ?_
    (fun s _ => solenoidalFields.smul_mem c (S_solenoidal _ _ _ s)) ?_ t ht
  · rw [S_initial _ _ _ hv]
  intro s hs
  have hd : HasDerivAt (fun r => realize 0 (S Y hY v r)) (-interaction 0 Y (S Y hY v s)) s :=
    S_hasDerivAt Y hY v hv 0 s hs
  simpa only [map_smul,smul_neg] using hd.fun_const_smul c

theorem commutes (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    S Y hY (-mixed Y v) t = -mixed Y (S Y hY v t) := by
  refine S_unique Y hY _ (solenoidalFields.neg_mem (mixed_divergence Y v))
    (fun s => -mixed Y (S Y hY v s)) ?_
    (fun _ _ => solenoidalFields.neg_mem (mixed_divergence _ _)) ?_ t ht
  · rw [S_initial _ _ _ hv]
  intro s hs
  let L := (ambient 0).comp (extendOperator (0+2) 0 (linearized Y) (linearized_bound Y 0))
  have hL (z : SmoothField) : L (ofSmooth (0+2) z) = realize 0 (mixed Y z) := by
    simp only [L, ContinuousLinearMap.comp_apply, extendOperator_ofSmooth, ambient_ofSmooth]
    rfl
  have hD : HasDerivAt (fun r => ofSmooth (0+2) (S Y hY v r))
      (ofSmooth (0+2) (-mixed Y (S Y hY v s))) s := by
    apply FlowSobolevGenerator.hasDerivAt_of_ambient
    change HasDerivAt (fun r => realize (0+2) (S Y hY v r))
      (realize (0+2) (-mixed Y (S Y hY v s))) s
    rw [map_neg, realize_mixed]
    exact S_hasDerivAt Y hY v hv (0+2) s hs
  have h := (L.hasFDerivAt.comp_hasDerivAt s hD).neg
  simp only [Function.comp_def,hL,realize_mixed] at h
  simp only [map_neg (realize 0),realize_mixed]
  exact h

theorem generator (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => realize m (S Y hY v s))
      (realize m (S Y hY (-mixed Y v) t)) t := by
  rw [commutes Y hY v hv t ht,map_neg,realize_mixed]
  exact S_hasDerivAt Y hY v hv m t ht

end ControlFoundations.DistributionGroup
