module
public import SingleControl.JointExtensionData
public import SingleControl.PulseVariationCost
public import SingleControl.CalibrationTerminal
public import SingleControl.CalibrationChannel

/-! # Variation bounds for a sequence of ordinary wall loads -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Pulse.Cartesian SingleControl.Calibration
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K T M R : ℝ} {l : VelocityInterpolation Ω K}


variable {B : V Ω T →L[ℝ] Load Ω T} {u : V Ω T} {U : ℝ → H Ω}
    {x : H Ω} {F : Load Ω T}

theorem drift_norm (hb : Bounded B M) (hM : 0 ≤ M) (u : V Ω T) :
    ‖B u‖ ≤ (M * ‖val Ω‖) * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb u] with t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [Real.norm_eq_abs]
  refine (ht z).trans ?_
  exact (mul_le_mul_of_nonneg_left ((val Ω).le_opNorm z) (by positivity :
    0 ≤ M * ‖u t‖)).trans_eq (by ring)

private theorem base_path (l : VelocityInterpolation Ω K)
    (B : V Ω T →L[ℝ] Load Ω T) : Path l 1 0 (0 : V Ω T) (0+B 0) 0 := by
  have hb : (0+B 0) = 0 := (zero_add (B 0)).trans (map_zero B)
  exact hb.symm ▸ path_zero l 1 T

private theorem norm_nil (E : Type) [NormedAddCommGroup E] : ‖(0 : E)‖ = 0 := norm_zero

private theorem energy_velocity (dom : Domain Ω Γ) (hb : Bounded B M)
    (hu : Path l 1 x u (F+B u) U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖U t‖ ^ 2 ≤ Real.exp (2/Cone.Rough.δ dom 1*M^2*T) *
      (‖x‖^2 + 2/Cone.Rough.δ dom 1 * ‖F‖^2) := by
  have hi : 0 ≤ ∫ r in (0:ℝ)..t, ‖u r - (0 : V Ω T) r‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  have h₀ := norm_nil (V Ω T)
  have hv := (le_add_of_nonneg_right (mul_nonneg (δ_pos dom one_pos).le hi)).trans
    (hu.compare (base_path l B) dom one_pos hb t ht)
  simp only [Pi.zero_apply,sub_zero,h₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hv
  exact hv

theorem energy (dom : Domain Ω Γ) (hT : 0 ≤ T) (l : VelocityInterpolation Ω K) (M R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : H Ω} {F : Load Ω T} {B : V Ω T →L[ℝ] Load Ω T}
      {u : V Ω T} {U : ℝ → H Ω}, ‖x‖ ≤ R → ‖F‖ ≤ R → Bounded B M →
        Path l 1 x u (F+B u) U → ‖u‖ ≤ C ∧ ∀ t ∈ Icc 0 T, ‖U t‖ ≤ C := by
  let d := Cone.Rough.δ dom 1
  have hd : 0 < d := δ_pos dom one_pos
  let Q := Real.exp (2/d*M^2*T) * (R^2 + 2/d * R^2)
  have hq : 0 ≤ Q := by unfold Q; positivity
  refine ⟨Real.sqrt (Q/d) + Real.sqrt Q,by positivity,?_⟩
  intro x F B u U hx hf hb hu
  have he : Real.exp (2/d*M^2*T) * (‖x‖^2 + 2/d * ‖F‖^2) ≤ Q :=
    mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by positivity)))
      (Real.exp_pos _).le
  have h₀ := norm_nil (V Ω T)
  constructor
  · have hs : Solves l 1 x B F u := ⟨U,hu⟩
    have hh := hs.bound (solves_zero l 1 B) dom hT one_pos hb
    simp only [sub_zero,h₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hh
    exact (Real.le_sqrt_of_sq_le ((le_div_iff₀' hd).mpr (hh.trans he))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  intro t ht
  exact (Real.le_sqrt_of_sq_le ((energy_velocity dom hb hu ht).trans he)).trans
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem variation (dom : Domain Ω Γ) (hT : 0 ≤ T)
    (hu : Path l 1 x u F U) (hc : 0 ≤ M) (hv : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M)
    {A D : ℝ} (ha : ‖(curl Ω).compLpL 2 (time T) u‖ ≤ A) (hd : ‖F‖ ≤ D) (z : X Ω) :
    Variation T (rateCost dom K M * (T + A^2 + D^2) * ‖curl Ω z‖)
      (fun t => ⟪U t,val Ω z⟫_ℝ) := by
  have he : ∀ᵐ t ∂time T, ‖val Ω (u t)‖ ≤ M := by
    filter_upwards [hu.agrees,ae_restrict_mem measurableSet_Icc] with t he ht
    rw [← he]
    exact hv t ht
  obtain ⟨hi,hr⟩ := integral_rhs dom l u F hT he hu.dual (curl Ω z)
  rw [reconstruction_curl] at hi hr
  have hr' := (Variation.constant T ⟪val Ω z,x⟫_ℝ).add (Variation.rate hi)
  rw [zero_add] at hr'
  refine (hr'.enlarge (hr.trans ?_)).congr ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ha 2))
        (pow_le_pow_left₀ (norm_nonneg _) hd 2))
      (by unfold rateCost inverseNorm; positivity)) (norm_nonneg _)
  · intro t ht
    dsimp only
    rw [real_inner_comm _ (U t),hu.equation t ht,intervalIntegral.integral_of_le ht.1]


end SingleControl.Reflection.Joint
