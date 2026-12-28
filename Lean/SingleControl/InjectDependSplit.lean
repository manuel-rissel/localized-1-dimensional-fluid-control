module
public import SingleControl.InjectDependMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the nonlinear difference for arbitrary wall signals -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


variable {c k : ℝ}

def advection (dom : Domain Ω Γ) (u v : Scalar Ω) :=
  advect (reconstruction dom.curl_bijective u) v

theorem advection_bound (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u : Scalar Ω) (hv : MemLp ⇑v 4 μ) :
    ‖advection dom u v‖^2 ≤ K*factor dom*‖u‖^2*scalarFour v^2 := by
  have hk := l.nonneg
  have h := product_sq l (reconstruction dom.curl_bijective u) hv
  rw [curl_reconstruction] at h
  apply h.trans
  rw [sq ‖u‖,← mul_assoc (K*factor dom),mul_assoc K (factor dom)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rec_bound dom u) hk) (norm_nonneg _)) (sq_nonneg _)

theorem split_transport (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hu : MemLp ⇑u 4 μ) (hv : MemLp ⇑v 4 μ) (hq : MemLp ⇑L.q 4 μ) (c : ℝ)
    (ht : MemLp ⇑(u-v-c • L.q) 4 μ) :
    advection dom u u - advection dom v v = advection dom u (u-v-c • L.q) +
      advection dom (u-v) v + c • advection dom u L.q := by
  let R := reconstruction dom.curl_bijective
  have ha (x : Scalar Ω) {w : Scalar Ω} (h : MemLp ⇑w 4 μ) :
      ⇑(advection dom x w) =ᵐ[μ] fun y => w y • val Ω (R x) y :=
    product_ae l _ h
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (advection dom u u) (advection dom v v),
    Lp.coeFn_add (advection dom u (u-v-c • L.q) + advection dom (u-v) v)
      (c • advection dom u L.q),
    Lp.coeFn_add (advection dom u (u-v-c • L.q)) (advection dom (u-v) v),
    Lp.coeFn_smul c (advection dom u L.q),ha u hu,ha v hv,ha u ht,ha (u-v) hv,ha u hq,
    Lp.coeFn_sub (u-v) (c • L.q),Lp.coeFn_sub u v,Lp.coeFn_smul c L.q,
    Lp.coeFn_sub (val Ω (R u)) (val Ω (R v))] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  rw [h₁,h₂,Pi.sub_apply,Pi.add_apply,h₃,h₄,Pi.add_apply,Pi.smul_apply,h₅,h₆,h₇,
    h₈,h₉,h₁₀,Pi.sub_apply,h₁₁,Pi.sub_apply,h₁₂,Pi.smul_apply,map_sub,map_sub,h₁₃,
    Pi.sub_apply,sub_smul,sub_smul,smul_sub,smul_eq_mul,← smul_smul]
  abel

def residual (dom : Domain Ω Γ) (L : Lift Ω ψ) (u v : Scalar Ω) (c k : ℝ) :=
  (advection dom (u-v) v + c • advection dom u L.q) + (k • L.V - c • L.D)

def total (dom : Domain Ω Γ) (u : Scalar Ω) (V f : H Ω) :=
  curlFlux 1 (reconstruction dom.curl_bijective u) V f

theorem sum_squares {X : Type*} [NormedAddCommGroup X] (x y : X) :
    ‖x+y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖-‖y‖)])

theorem power_bound (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hu : MemLp ⇑u 4 μ) (hv : MemLp ⇑v 4 μ) (hq : MemLp ⇑L.q 4 μ) (f g : H Ω)
    (hd : DirichletGraph (u-v-c • L.q) (V-Dg-c • L.D)) (k : ℝ) :
    2 * ⟪V-Dg-c • L.D,total dom u V f-total dom v Dg g + k • L.V⟫_ℝ ≤
      2*(‖residual dom L u v c k‖^2 + ‖f-g‖^2) := by
  let H := V-Dg-c • L.D
  let A := residual dom L u v c k + turnField Ω (f-g)
  have h : total dom u V f-total dom v Dg g + k • L.V =
      advection dom u (u-v-c • L.q) + A - H := by
    unfold total curlFlux
    rw [curl_reconstruction,curl_reconstruction,one_smul,one_smul]
    have hs := split_transport dom l hu hv hq c hd.memLp
    unfold advection at hs
    rw [sub_eq_iff_eq_add.mp hs]
    unfold H A residual advection
    rw [map_sub (turnField Ω) f g]
    abel
  rw [h,inner_sub_right,inner_add_right,advection,dom.advect_cancel _ hd,zero_add]
  have hA := sum_squares (residual dom L u v c k) (turnField Ω (f-g))
  rw [turnField_norm] at hA
  refine le_trans ?_ hA
  change 2 * (⟪H,A⟫_ℝ - ⟪H,H⟫_ℝ) ≤ ‖A‖^2
  rw [real_inner_self_eq_norm_sq]
  nlinarith only [real_inner_le_norm H A,sq_nonneg (‖H‖-‖A‖),sq_nonneg ‖H‖]

end SingleControl.Injection
