module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointEvolutionPath

/-!
# Homogeneous evolution on a shortened interval

We use the same forward solution as in the controlled evolution. Evaluating
at time r is realized by running the equation on the full unit interval
with background rY. This also covers r = 0.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointHomogeneous

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalMean

attribute [local irreducible] TorusSobolev.HasOrder

abbrev U (Y : SmoothField) (hY : Y ∈ solenoidalFields) (z : SmoothField) (t : ℝ) : SmoothField :=
  AdjointEvolution.S Y hY z t

theorem initial (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (z : SmoothField) (hz : z ∈ solenoidalFields) : U Y hY z 0 = z :=
  AdjointEvolution.S_initial Y hY z hz

theorem sol (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (z : SmoothField) (t : ℝ) : U Y hY z t ∈ solenoidalFields :=
  AdjointEvolution.S_solenoidal Y hY z t

theorem mean (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (z : SmoothField) (t : ℝ) : physicalMean (U Y hY z t) = physicalMean z :=
  AdjointEvolution.S_mean Y hY z t

theorem equation (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (z : SmoothField) (hz : z ∈ solenoidalFields) (m : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => realize m (U Y hY z t))
      (-projectedMixed m Y (U Y hY z s) (smooth _) (smooth _) (periodic _) (periodic _)) s :=
  AdjointEvolution.S_hasDerivAt Y hY z hz m s hs

theorem rescaled (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (z : SmoothField) (hz : z ∈ solenoidalFields)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (m : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => realize m (U Y hY z (r*t)))
      (-projectedMixed m (r • Y : SmoothField) (U Y hY z (r*s))
        (smooth _) (smooth _) (periodic _) (periodic _)) s := by
  have hrs : r*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_right hr.1 hs.2).trans hr.2⟩
  have h := (equation Y hY z hz m (r*s) hrs).scomp s ((hasDerivAt_id' s).const_mul r)
  rw [mul_one,smul_neg] at h
  rw [AdjointEvolution.mixed_smul]
  exact h

end ControlFoundations.AdjointHomogeneous
