module
public import SingleControl.AppendixEstimatesPair

/-! Pair the energy of a symmetric smoothing operator against the actual
dual derivative. In particular the equation holds for differences. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
local notation "μ" => volume.restrict (Icc a b)
local notation "D" => StrongDual ℝ X

def Symmetric (L : D →L[ℝ] X) : Prop :=
  ∀ g h : D, g (L h) = h (L g)

theorem Symmetric.sub {L K : D →L[ℝ] X} (h : Symmetric L) (k : Symmetric K) :
    Symmetric (L-K) := by
  intro g f
  rw [sub_apply,sub_apply L K g,map_sub,map_sub,h g f,k g f]

theorem pair (L : D →L[ℝ] X) (h : Symmetric L) (x : X) (g : D) :
    ⟪T.inclusion x,T.inclusion (L g)⟫_ℝ = g (L (T.energyToDual x)) :=
  h (T.energyToDual x) g

theorem symmetric_identity (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (L : D →L[ℝ] X) (h : Symmetric L) :
    ‖T.inclusion (L (curve q c t))‖^2 - ‖T.inclusion (L (curve q c s))‖^2 =
      2 * ∫ r in s..t, q r (L (T.energyToDual (L (T.energyToDual (u r))))) := by
  refine (pair_integral (T.inclusion.comp L) q c hs ht).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) he] with r hr
  simp only [ContinuousLinearMap.comp_apply,hr,pair T L h]

variable [CompleteSpace X]

def z (q : Lp D 2 μ) (c : D) (n : ℕ) (r : ℝ) := T.inclusion (smooth T n (curve q c r))

theorem z_eq (q : Lp D 2 μ) (c : D) {t : ℝ} {x : X}
    (h : curve q c t = T.energyToDual x) (n : ℕ) :
    z T q c n t = T.inclusion (regular T n x) := by
  rw [z,h,regular]
  rfl

theorem z_point (q : Lp D 2 μ) (c : D) {t : ℝ} {x : X}
    (h : curve q c t = T.energyToDual x) :
    Tendsto (fun n => z T q c n t) atTop (𝓝 (T.inclusion x)) := by
  simp_rw [z_eq T q c h]
  exact (T.inclusion.continuous.tendsto _).comp (regular_tendsto T x)

theorem z_continuous (hab : a ≤ b) (q : Lp D 2 μ) (c : D) (n : ℕ) :
    ContinuousOn (z T q c n) (Icc a b) :=
  (T.inclusion.continuous.comp (smooth T n).continuous).comp_continuousOn (curve_cont q c hab)

theorem z_energy (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (n : ℕ) :
    ‖z T q c n t‖^2 - ‖z T q c n s‖^2 =
      2 * ∫ r in s..t, q r (regular T n (regular T n (u r))) :=
  symmetric_identity T q c he hs ht (smooth T n) (symmetric T n)

theorem difference_energy (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (m n : ℕ) :
    ‖z T q c m t - z T q c n t‖^2 - ‖z T q c m s - z T q c n s‖^2 =
      2 * ∫ r in s..t, q r ((regular T m - regular T n) ((regular T m - regular T n) (u r))) := by
  have hm : Symmetric (smooth T m) := symmetric T m
  have hn : Symmetric (smooth T n) := symmetric T n
  have h := symmetric_identity T q c he hs ht _ (hm.sub hn)
  simp only [sub_apply,map_sub] at h
  simpa only [z,regular,ContinuousLinearMap.comp_apply,sub_apply,map_sub] using h

end SingleControl.AppendixEstimates
