module
public import SingleControl.InjectWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Spatial separation of heat packets with distinct durations -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


def mass (q : Scalar Ω) := ∫ x in Ω, q x
def sample (f : Plane → ℝ) (R : ℝ) (q : Scalar Ω) :=
  ∫ x in Ω, nearWall f R x * q x

theorem product_sq_bound {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {x y : Y} (hx : ‖x‖^2 ≤ C) (hy : ‖y‖^2 ≤ M) : (⟪x,y⟫_ℝ)^2 ≤ C*M := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs,mul_pow] at h
  exact h.trans (mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx))

theorem UnitHeat.scalar (h : UnitHeat Ω ψ M r x) :
    ‖x‖^2 ≤ M/r := by
  obtain ⟨_,_,_,_,_,_,_,_,he,_,_,rfl⟩ := h
  exact he _ (right_mem_Icc.mpr (sq_nonneg _))

theorem UnitHeat.dual (dom : Domain Ω Γ) (h : UnitHeat Ω ψ M r x)
    (hr : 0 < r) (hd : DirichletGraph y Dg) (hg : ‖Dg‖^2 ≤ C) :
    (⟪y,x⟫_ℝ)^2 ≤ C*(r*M) := by
  obtain ⟨u,a,P,G,_,_,hp,h₀,_,hG,_,rfl⟩ := h
  obtain ⟨B,_,hb⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨z,hz⟩ := hb (P (r^2))
  have hu : WeakPoisson (P (r^2)-P 0) z (B (P (r^2))) := by rwa [h₀,sub_zero]
  have hf := Reset.flux_increment hp.equation hp.flux (right_mem_Icc.mpr (sq_nonneg _)) hu
  have h : ‖B (P (r^2))‖^2 ≤ r^2 * work (r^2) G := by
    simpa only [work,Pi.zero_apply,zero_apply,one_smul,zero_sub,norm_neg] using hf
  rw [← neg_sq,← hd.energy_test hz]
  exact product_sq_bound hg (h.trans ((mul_le_mul_of_nonneg_left hG (sq_nonneg _)).trans_eq
    (by field_simp)))

theorem sample_estimate (dom : Domain Ω Γ) (hf : Depth Ω f) :
    ∃ C > 0, ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ r > 0, ∀ q : Scalar Ω,
      UnitHeat Ω ψ M r q →
      (sample f R q)^2 ≤ C*M*(R/r) ∧ (mass q - sample f R q)^2 ≤ C*M*(r/R) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨C,hC,hc⟩ := window_estimates dom hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with R h hr'
  have hR : 0 < R := hr'
  let p := continuous_mem dom (near_smooth hf.smooth R).continuous
  let z := continuous_mem dom (far_smooth hf.smooth R).continuous
  let v := continuous_mem dom (continuous_gradient (far_smooth hf.smooth R))
  have hw (x : Plane) (hx : x ∈ frontier Ω) : farWall f R x = 0 := by
    simp [farWall,nearWall,sectionValue,hf.zero _ hx,window_zero]
  have hd := smooth_graph dom (far_smooth hf.smooth R) hw z.coeFn_toLp v.coeFn_toLp
  intro r hr q hq
  have hi : Integrable (fun x => nearWall f R x*q x) (volume.restrict Ω) :=
    p.integrable_mul (Lp.memLp q)
  have he : sample f R q = ⟪p.toLp _,q⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  have he' : mass q - sample f R q = ⟪z.toLp _,q⟫_ℝ := by
    rw [L2.inner_def,mass,sample,← integral_sub ((Lp.memLp q).integrable (by norm_num)) hi]
    apply integral_congr_ae
    filter_upwards [z.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,farWall]
    ring
  constructor
  · rw [he]
    exact (product_sq_bound (h.1 _ p.coeFn_toLp) hq.scalar).trans_eq (by ring)
  · rw [he']
    exact (hq.dual dom hr hd (h.2 _ v.coeFn_toLp)).trans_eq (by ring)

end SingleControl.Injection
