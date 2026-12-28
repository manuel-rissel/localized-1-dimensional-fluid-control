module
public import SingleControl.InjectFinal
public import SingleControl.HamiltonReset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the same body force across successive operations -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

def initialDrive (h : d ≤ T) (f : Drive Ω T) : Drive Ω d :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right h))).toLp _

theorem initialDrive_ae (h : d ≤ T) (f : Drive Ω T) :
    ⇑(initialDrive h f) =ᵐ[volume.restrict (Icc (0:ℝ) d)] ⇑f := MemLp.coeFn_toLp _

theorem initialDrive_continuous (h : d ≤ T) :
    Continuous (initialDrive h : Drive Ω T → Drive Ω d) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← force_difference,← force_difference]
  apply le_trans _ (cost_mono (Ioo_subset_Ioo_right h) ((Lp.memLp f).sub (Lp.memLp g)))
  apply le_of_eq
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (initialDrive_ae h f),
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (initialDrive_ae h g)]
    with x hx hy
  rw [Pi.sub_apply,hx,hy,Pi.sub_apply]

def initialData (h : d ≤ T) (p : Data Ω T) : Data Ω d := (p.1,initialDrive h p.2)

theorem initialData_continuous (h : d ≤ T) :
    Continuous (initialData h : Data Ω T → Data Ω d) :=
  continuous_fst.prodMk ((initialDrive_continuous h).comp continuous_snd)

theorem finalDrive_ae (h : d ≤ T) (f : Drive Ω T) (ha : 0 ≤ d-r^2) :
    (fun t => initialDrive h f (d-r^2+t)) =ᵐ[volume.restrict (Icc (0:ℝ) (r^2))]
      fun t => f (d-r^2+t) := by
  have hs : MeasurePreserving (fun t => d-r^2+t)
      (volume.restrict (Icc (0:ℝ) (r^2))) (volume.restrict (Icc (d-r^2) d)) := by
    have he : (fun t => d-r^2+t) ⁻¹' Icc (d-r^2) d = Icc 0 (r^2) := by
      ext t
      simp only [mem_preimage,mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [← he]
    exact (measurePreserving_add_left volume (d-r^2)).restrict_preimage measurableSet_Icc
  exact hs.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha) (initialDrive_ae h f))

theorem Vorticity.force {dom : Domain Ω Γ} {f : ℝ → Plane → ℝ}
    {z : ℝ → Scalar Ω} {V : ℝ → H Ω} (h : Vorticity dom d x F f z V)
    (he : F =ᵐ[volume.restrict (Icc (0:ℝ) d)] G) : Vorticity dom d x G f z V := by
  have hh : (fun t => curlFlux 1 (velocity dom z t) (V t) (F t)) =ᵐ[volume.restrict (Icc 0 d)]
      fun t => curlFlux 1 (velocity dom z t) (V t) (G t) :=
    he.mono (fun t ht => congrArg (curlFlux 1 (velocity dom z t) (V t)) ht)
  exact ⟨h.initial,h.continuous,h.gradient,h.dissipation,h.flux.ae_eq hh,
    h.equation.congr_flux hh⟩

end SingleControl.Injection
