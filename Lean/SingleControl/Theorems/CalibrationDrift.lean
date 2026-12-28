module
public import SingleControl.CalibrationAnswer
public import SingleControl.Theorems.StabilityLipschitz

/-! # Physical realization of the window transport in the angle limit -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {Ω : Set Plane} {T : ℝ} {Z Z' : ℝ → H Ω}
  {J J' : ℝ → Scalar Ω →L[ℝ] H Ω}
  {P Q : Cone.Rough.V Ω T →L[ℝ] Load Ω T}

theorem multiply_sum (h : Multiplies T Z J) (h' : Multiplies T Z' J') :
    Multiplies T (Z+Z') (J+J') := by
  filter_upwards [h,h'] with t ht ht'
  intro q
  filter_upwards [ht q,ht' q,Lp.coeFn_add (J t q) (J' t q),
    Lp.coeFn_add (Z t) (Z' t)] with x hx hx' hw hz
  change (J t q + J' t q) x = q x • (Z t + Z' t) x
  rw [hw,hz,Pi.add_apply,Pi.add_apply,hx,hx',smul_add]

theorem transport_sum (h : Transported P J) (h' : Transported Q J') :
    Transported (P+Q) (J+J') := by
  intro w
  filter_upwards [h w,h' w,Lp.coeFn_add (P w) (Q w)] with t ht ht' he
  intro z
  let p := curl Ω (w t)
  change (P w + Q w) t z = -⟪val Ω z,turnField Ω (J t p + J' t p)⟫_ℝ
  have hh := congrArg (fun g : X Ω →L[ℝ] ℝ => g z) he
  refine hh.trans ?_
  change P w t z + Q w t z = _
  refine (congrArg₂ (· + ·) (ht z) (ht' z)).trans ?_
  exact (show -⟪val Ω z,turnField Ω (J t p + J' t p)⟫_ℝ =
      -⟪val Ω z,turnField Ω (J t p)⟫_ℝ + -⟪val Ω z,turnField Ω (J' t p)⟫_ℝ by
    rw [map_add (turnField Ω),inner_add_right,neg_add]).symm

/-- The first vector is the motion induced by the two cuts and the probes
at unit angle and gain. The last term is the passive pulse displacement. -/
def packetDrift (a b η μ : ℝ) (γ : ℝ → ℝ) (Y X₀ : H Ω) : ℝ → H Ω :=
  (fun t => γ t • Y) + (Ioc a b).indicator (fun _ => η • X₀ + μ • Y)

variable {Ω : Set Plane} {a b η μ : ℝ} {Y X₀ : H Ω}
  {M N : Scalar Ω →L[ℝ] H Ω}

theorem multiply_window
    (hM : ∀ q : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, M q x = q x • (η • X₀ x))
    (hN : ∀ q : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, N q x = q x • Y x) :
    Multiplies T ((Ioc a b).indicator (fun _ => η • X₀ + μ • Y))
      ((Ioc a b).indicator (fun _ => M + μ • N)) := by
  refine Eventually.of_forall fun t q => ?_
  by_cases ht : t ∈ Ioc a b
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    change ∀ᵐ x ∂volume.restrict Ω, (M q + μ • N q) x = q x • (η • X₀ + μ • Y) x
    filter_upwards [hM q,hN q,Lp.coeFn_add (M q) (μ • N q),
      Lp.coeFn_smul μ (N q),Lp.coeFn_add (η • X₀) (μ • Y),Lp.coeFn_smul η X₀,
      Lp.coeFn_smul μ Y] with x hm hn ha hb hc hd he
    rw [ha,hc,Pi.add_apply,Pi.add_apply,hb,hd,he,Pi.smul_apply,Pi.smul_apply,
      Pi.smul_apply,hm,hn,smul_add,smul_comm μ]
  rw [indicator_of_notMem ht,indicator_of_notMem ht]
  change ∀ᵐ x ∂volume.restrict Ω, (0 : H Ω) x = q x • (0 : H Ω) x
  filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
  rw [hx]
  exact (smul_zero _).symm

end SingleControl.Calibration
