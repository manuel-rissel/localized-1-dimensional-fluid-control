module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Rotation

/-! # Derivative of the radial mean in terms of the vorticity -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

attribute [local instance] Measure.Subtype.measureSpace

theorem compact_derivative {f : ℝ × Plane → Plane} {d : Plane → Plane}
    (hc : IsCompact D) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ z, HasDerivAt (fun r => f (r,z)) (d z) t) :
    HasDerivAt (fun r => ∫ z in D, f (r,z)) (∫ z in D, d z) t := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hc
  rw [integrate_section hc hf.continuous]
  have hh := ((integrate hc (F := Plane)).hasFDerivAt.comp t
    (section_derivative (K := D) hf t)).hasDerivAt
  refine hh.congr_deriv ?_
  change integrate hc _ = _
  rw [integrate_eq,← integral_subtype hc.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  exact (((hf.differentiable (by simp) (t,z.1)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1))).unique (hd z.1))

def average (ρ : Plane → ℝ) (u : Plane → Plane) (x : Plane) (t : ℝ) : Plane :=
  ∫ z in tsupport ρ, ρ z • u (x+t • z)

def twist (ρ f : Plane → ℝ) (x : Plane) (t : ℝ) : Plane :=
  ∫ z in tsupport ρ, ρ z • f (x+t • z) • J z

theorem average_deriv (h : Weight ρ) (hu : ContDiff ℝ ∞ u) (x : Plane) (t : ℝ) :
    HasDerivAt (average ρ u x) (∫ z in tsupport ρ, ρ z • fderiv ℝ u (x+t • z) z) t := by
  apply compact_derivative (f := fun p => ρ p.2 • u (x+p.1 • p.2)) h.compact
    ((h.smooth.comp contDiff_snd).smul
      (hu.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))))
  intro z
  exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).smul_const z |>.const_add x)).const_smul (ρ z) |>.congr_deriv
      (by simp)

def Solves (Ω : Set Plane) (u : Plane → Plane) (f : Plane → ℝ) : Prop :=
  ∀ y ∈ Ω, (fderiv ℝ u y (1,0)).1 + (fderiv ℝ u y (0,1)).2 = 0 ∧
    (fderiv ℝ u y (1,0)).2 - (fderiv ℝ u y (0,1)).1 = f y

def Inside (Ω : Set Plane) (ρ : Plane → ℝ) (x : Plane) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ tsupport ρ, x + t • z ∈ Ω

theorem average_eq (h : Weight ρ) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hs : Solves Ω u f) (hi : Inside Ω ρ x) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (average ρ u x) (twist ρ f x t) t := by
  let g (z : Plane) := ρ z • J (fderiv ℝ u (x+t • z) (J z))
  let k (z : Plane) := ρ z • f (x+t • z) • J z
  have hi' : Continuous (fun z : Plane => x+t • z) := by fun_prop
  have hg : Continuous g := h.smooth.continuous.smul (J.continuous.comp
    (((hu.continuous_fderiv (by simp)).comp hi').clm_apply J.continuous))
  have hk : Continuous k := h.smooth.continuous.smul
    ((hf.continuous.comp hi').smul J.continuous)
  have h₀ : (∫ z in tsupport ρ, g z) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact angular_average h hu x ht.1
    · intro z hz
      simp [g,image_eq_zero_of_notMem_tsupport hz]
  apply (average_deriv h hu x t).congr_deriv
  change _ = ∫ z in tsupport ρ, k z
  rw [← add_zero (∫ z in tsupport ρ, k z),← h₀,← integral_add
    (hk.continuousOn.integrableOn_compact h.compact)
    (hg.continuousOn.integrableOn_compact h.compact)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isClosed_tsupport ρ).measurableSet] with z hz
  obtain ⟨h₁,h₂⟩ := hs _ (hi t (Ioo_subset_Icc_self ht) z hz)
  rw [divcurl_matrix _ h₁ z,h₂,smul_add]

/-- The error of the local average is a nonsingular integral over a
fixed compact set. Only the scalar data ever need to be differentiated. -/
def correction (ρ f : Plane → ℝ) (x : Plane) : Plane :=
  ∫ t in Icc (0:ℝ) 1, twist ρ f x t

theorem average_identity (h : Weight ρ) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hs : Solves Ω u f) (hi : Inside Ω ρ x) :
    u x = (∫ y in Ω, ρ (y-x) • u y) - correction ρ f x := by
  have hc : Continuous (average ρ u x) :=
    continuous_iff_continuousAt.mpr fun t => (average_deriv h hu x t).continuousAt
  have hg : Continuous (twist ρ f x) :=
    (smooth_integral (f := fun p : ℝ × Plane => ρ p.2 • f (x + p.1 • p.2) • J p.2)
      h.compact ((h.smooth.comp contDiff_snd).smul
        ((hf.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))).smul
          (J.contDiff.comp contDiff_snd)))).continuous
  have he : correction ρ f x = average ρ u x 1 - average ρ u x 0 := by
    rw [correction,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
      (fun _ ht => average_eq h hu hf hs hi ht) (hg.intervalIntegrable _ _)
  have h₀ : average ρ u x 0 = u x := by
    rw [average,setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [zero_smul,add_zero,integral_smul_const,h.mass,one_smul]
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  have h₁ : average ρ u x 1 = ∫ y in Ω, ρ (y-x) • u y := by
    rw [average,setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
    · rw [← integral_add_left_eq_self (fun y => ρ (y-x) • u y) x]
      simp
    · intro y hy
      have hx : y-x ∉ tsupport ρ := fun hz => hy (by
        simpa using hi 1 (right_mem_Icc.mpr zero_le_one) (y-x) hz)
      rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  rw [he,h₀,h₁,sub_sub_cancel]

end Planar.Interior.SmoothReturn
