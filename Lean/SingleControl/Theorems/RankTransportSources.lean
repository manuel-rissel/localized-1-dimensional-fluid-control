module

public import SingleControl.Theorems.RankTransportSigned

/-! # Periodic local representatives and the supported generator -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier PhysicalPhaseSpace
open RealSmoothSobolev hiding smoothImage
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

open AdjointSpatial (support spin support_spin spin_leray)
open AdjointMean (bump bump_support center center_eq mean_center support_center)
open AdjointTests (source source_mem source_support)
open AdjointStable (Preserves scaled_convection scaled_realize)
open LocalizedProjectedSpanning (Source)
open PhysicalMeanZeroDensity
open NormalizedLocalizedBump (Data)
open SmoothFamily (LocalForcingAvailable)

variable {M : Submodule ℝ periodicL2}

/-- Curls of localized vector tests modulo the available directions
are represented by the curls of two fixed bumps. -/
def family (d : Data ω) := curl.comp (bump d)

def periodicSpace (M : Submodule ℝ periodicL2) (d : Data ω) :=
  enlarged M (smoothImage.comp (family d))

theorem localized_curl (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hl : LocalForcingAvailable m E ω) (d : Data ω)
    {F : SmoothField} (hF : support F ⊆ ω) :
    smoothImage (curl F) ∈ periodicSpace M d := by
  apply mem_enlarged.mpr
  refine ⟨physicalMean F,?_⟩
  change smoothImage (curl F) - smoothImage (curl (bump d (physicalMean F))) ∈ M
  rw [← map_sub,← map_sub,← center_eq,hM,AdjointScalar.velocity_curl_eq_leray,
    mean_center,map_zero,sub_zero,realize_lerayField]
  exact hl _ (support_center d F hF) (mean_center d F)

/-- Conservative scalar transport is the curl of the rotated flux. -/
theorem transport_spin (F Y : SmoothField) :
    transport Y (curl F) = curl (spin F Y) := by
  unfold transport
  congr 1
  apply Subtype.ext
  funext x
  rw [DistributionCancel.rotate_apply,DistributionSkew.product_apply]
  exact map_smul LinearizedProjectionBounds.quarterTurnCLM _ _

theorem local_transport (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hl : LocalForcingAvailable m E ω) (d : Data ω)
    {F : SmoothField} (hF : support F ⊆ ω) (Z : SmoothField) :
    smoothImage (transport Z (curl F)) ∈ periodicSpace M d := by
  rw [transport_spin]
  exact localized_curl hM hl d ((support_spin _ _).trans hF)

/-- The coupling is always supported at the original source, regardless
of the support of the transported scalar. -/
theorem local_coupling (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hl : LocalForcingAvailable m E ω) (d : Data ω)
    (s : Source ω) (p : scalars) :
    smoothImage (transport (velocity p) (curl (lerayField (source s)))) ∈ periodicSpace M d := by
  rw [AdjointScalar.curl_leray]
  exact local_transport hM hl d (source_support s) _

/-- Both pieces of the generator on a localized representative are local. -/
theorem local_rate (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hl : LocalForcingAvailable m E ω) (d : Data ω)
    (s : Source ω) (a : ℝ × ℝ) :
    smoothImage (scalarRate (lerayField (source s)) (family d a)) ∈ periodicSpace M d := by
  rw [scalarRate,map_neg,map_add]
  exact (periodicSpace M d).neg_mem ((periodicSpace M d).add_mem
    (local_transport hM hl d (bump_support d a) _) (local_coupling hM hl d s _))

end SingleControl.Theorems.RankTransport
