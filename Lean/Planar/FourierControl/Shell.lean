module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Subgroup

/-! # The Stokes eigenvalue of all real modes on a single circle -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open TorusLaplacian ViscousProfiles

variable {Z : Set Freq}

/-- A single shell is a finite-dimensional real velocity subspace. -/
theorem finite_hull [Fintype Z] : FiniteDimensional ℝ (Modes.hull phases Z) := by
  apply FiniteDimensional.span_of_finite
  apply (Set.finite_range (fun i : Z × Bool => mode i.1.val i.2)).subset
  rintro u ⟨k,hk,hu⟩
  rcases hu with rfl | rfl
  · exact ⟨(⟨k,hk⟩,false),rfl⟩
  · exact ⟨(⟨k,hk⟩,true),rfl⟩

theorem hull_closed [Fintype Z] (m : ℕ) :
    IsClosed (((Modes.hull phases Z).map (realize m)) : Set (TorusSobolev.Sobolev (m:ℝ))) := by
  let _ := finite_hull (Z := Z)
  exact Submodule.closed_of_finiteDimensional _

theorem hull_sol (Z : Set Freq) : Modes.hull phases Z ≤ solenoidalFields := by
  apply Submodule.span_le.mpr
  rintro u ⟨k,_,hu⟩
  rcases hu with rfl | rfl
  · exact cosine_divergence k
  · exact sine_divergence k

theorem mode_mem {k : Freq} (hk : k ∈ Z) (b : Bool) : mode k b ∈ Modes.hull phases Z := by
  cases b
  · exact Submodule.subset_span ⟨k,hk,Or.inl rfl⟩
  · exact Submodule.subset_span ⟨k,hk,Or.inr rfl⟩

theorem drive_mem [Fintype Z] (c : Z × Bool → ℝ → ℝ) (t : ℝ) :
    drive (seed Z) c t ∈ Modes.hull phases Z := by
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (mode_mem i.1.property _))

def eigenvalue (r : ℤ) : ℝ := period^2 * r

theorem symbol_len (j : Frequency) : stokesSymbol j = (eigenvalue (lenSq (pair j)) : ℂ) := by
  rw [stokesSymbol_eq,FourierLeray.squaredFrequency_coordinates]
  congr 1
  simp only [eigenvalue,period,lenSq,pair]
  push_cast
  ring

theorem eigen_mode (m : ℕ) (k : Freq) (b : Bool) :
    viscousSobolev m (mode k b) (smooth _) (periodic _) =
      eigenvalue (lenSq k) • realize m (mode k b) := by
  apply Subtype.ext
  change (viscousSobolev m _ _ _).val = eigenvalue (lenSq k) • (realize m (mode k b)).val
  apply fourier.injective
  apply lp.ext
  funext j
  rw [viscousSobolev_eq_smooth,SmoothSobolev.ofSmoothVector_underlying,
    negativeLaplacianSmooth_fourier,FourierGalerkinSpace.fourier_real_smul]
  change stokesSymbol j • fourier (realize m (mode k b)).val j =
    eigenvalue (lenSq k) • fourier (realize m (mode k b)).val j
  by_cases h : lenSq (pair j) = lenSq k
  · rw [symbol_len,h,Complex.coe_smul]
  have hp : pair j ≠ k := fun he => h (by rw [he])
  have hn : pair j ≠ -k := fun he => h (by rw [he]; simp [lenSq])
  have hz : fourier (realize m (mode k b)).val j = 0 := by
    cases b
    · exact (supported m hp hn).1
    · exact (supported m hp hn).2
  rw [hz,smul_zero,smul_zero]

def stokesMap (m : ℕ) : SmoothField →ₗ[ℝ] TorusSobolev.Sobolev (m:ℝ) where
  toFun u := viscousSobolev m u (smooth _) (periodic _)
  map_add' x y := viscousSobolev_add m _ _ (smooth x) (smooth y) (periodic _) (periodic _)
  map_smul' a x := viscousSobolev_smul m _ (smooth x) (periodic _) a

theorem eigen_hull (m : ℕ) {r : ℤ} (h : ∀ k ∈ Z, lenSq k = r)
    {u : SmoothField} (hu : u ∈ Modes.hull phases Z) :
    viscousSobolev m u (smooth _) (periodic _) = eigenvalue r • realize m u := by
  have he : Modes.hull phases Z ≤ LinearMap.ker (stokesMap m - eigenvalue r • realize m) := by
    apply Submodule.span_le.mpr
    rintro u ⟨k,hk,he⟩
    change stokesMap m u - eigenvalue r • realize m u = 0
    rw [sub_eq_zero,← h k hk]
    rcases he with rfl | rfl
    · exact eigen_mode m k false
    · exact eigen_mode m k true
  exact sub_eq_zero.mp (he hu)

end Planar.FourierControl
