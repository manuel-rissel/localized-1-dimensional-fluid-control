module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.ThinVelocity
public import Boundary.ReferenceReversal
public import Boundary.PathComparison

/-! # Boundary-layer estimates in thin strips -/

@[expose] public noncomputable section
namespace Planar.Layers
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

/-- Quantitative form of the thin-strip estimate, with a tail term. -/
def StripBound (dom : Domain Ω Γ) (C : ℝ) : Prop :=
  ∀ (q B ε : ℝ), 0 ≤ q → 0 ≤ B → 0 ≤ ε → ∀ z : Scalar Ω,
    (∀ᵐ x ∂μΩ, |z x| ≤ B) →
    (∀ᵐ x ∂μΩ, q < Metric.infDist x (frontier Ω) → |z x| ≤ ε) →
    ∀ᵐ x ∂μΩ, ‖curlVelocity dom z x‖ ≤ C * (B*q + ε)

/-- A discrete version of the superlevel strips on page 87. Outside
successive strips of width increment r the upper bound halves. -/
def Strips (z : Scalar Ω) (B q r : ℝ) : Prop :=
  (∀ᵐ x ∂μΩ, |z x| ≤ B) ∧ ∀ n : ℕ, ∀ᵐ x ∂μΩ,
    q + n*r < Metric.infDist x (frontier Ω) → |z x| ≤ B * (1/2:ℝ)^(n+1)

theorem Strips.split (hz : Strips z B q r) (hr : 0 ≤ r) :
    ∃ z' : Scalar Ω, Strips z' (B/2) (q+r) r ∧
      (∀ᵐ x ∂μΩ, |(z-z' : Scalar Ω) x| ≤ B) ∧
      ∀ᵐ x ∂μΩ, q < Metric.infDist x (frontier Ω) → |(z-z' : Scalar Ω) x| ≤ 0 := by
  let U := {x : Plane | q < Metric.infDist x (frontier Ω)}
  have hm : MeasurableSet U := (isOpen_lt continuous_const
    (Metric.continuous_infDist_pt (frontier Ω))).measurableSet
  have hi := (Lp.memLp z).indicator hm
  let v := hi.toLp _
  have he : ⇑v =ᵐ[μΩ] U.indicator (⇑z) := hi.coeFn_toLp
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [he,hz.1,hz.2 0] with x hx hb ht
    rw [hx]
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
      simpa [div_eq_mul_inv] using ht (by simpa using (show q < _ from h))
    · rw [indicator_of_notMem h,abs_zero]
      exact div_nonneg ((abs_nonneg _).trans hb) (by norm_num)
  · intro n
    filter_upwards [he,hz.2 (n+1)] with x hx ht
    intro hd
    have hu : x ∈ U := lt_of_le_of_lt (by
      change q ≤ q+r+n*r
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr]) hd
    rw [hx,indicator_of_mem hu]
    have hs : q + (↑(n+1 : ℕ):ℝ) * r < Metric.infDist x (frontier Ω) := by
      push_cast
      linarith
    exact (ht hs).trans_eq (by rw [pow_succ]; ring)
  · filter_upwards [he,hz.1,Lp.coeFn_sub z v] with x hx hb hv
    rw [hv,Pi.sub_apply,hx]
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,sub_self,abs_zero]
      exact (abs_nonneg _).trans hb
    · rwa [indicator_of_notMem h,sub_zero]
  · filter_upwards [he,Lp.coeFn_sub z v] with x hx hv
    intro h
    rw [hv,Pi.sub_apply,hx,indicator_of_mem (show x ∈ U from h),sub_self,abs_zero]

theorem strips_finite (hC : 0 ≤ C) (hK : StripBound dom C)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hr : 0 ≤ r) (hz : Strips z B q r) (n : ℕ) :
    ∀ᵐ x ∂μΩ, ‖curlVelocity dom z x‖ ≤ C * B * (2*(q+r) + (1/2:ℝ)^n) := by
  induction n generalizing z B q with
  | zero =>
    filter_upwards [hK 0 B B le_rfl hB hB z hz.1 (hz.1.mono fun _ hx _ => hx)] with x hx
    refine hx.trans ?_
    rw [pow_zero,mul_zero,zero_add]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  | succ n ih =>
    obtain ⟨v,hv,hi,ho⟩ := hz.split hr
    have hh := hK q B 0 hq hB le_rfl (z-v) hi ho
    have ht := ih (div_nonneg hB (by norm_num)) (add_nonneg hq hr) hv
    have he : curlVelocity dom (z-v) + curlVelocity dom v = curlVelocity dom z := by
      rw [← map_add,sub_add_cancel]
    rw [← he]
    filter_upwards [hh,ht,Lp.coeFn_add (curlVelocity dom (z-v)) (curlVelocity dom v)]
      with x hx hy ha
    rw [ha,Pi.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hx hy).trans_eq (by rw [pow_succ]; ring))

/-- Discrete layer-cake estimate. The residual after n strips is bounded
globally by a geometric tail. No regularity of the level sets is needed. -/
theorem strips_velocity (hC : 0 ≤ C) (hK : StripBound dom C)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hr : 0 ≤ r) (hz : Strips z B q r) :
    ∀ᵐ x ∂μΩ, ‖curlVelocity dom z x‖ ≤ C * B * (2*(q+r)) := by
  filter_upwards [ae_all_iff.mpr (strips_finite hC hK hB hq hr hz)] with x hx
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  simpa only [add_zero] using ge_of_tendsto' ((ht.const_add (2*(q+r))).const_mul (C*B)) hx

end Planar.Layers
