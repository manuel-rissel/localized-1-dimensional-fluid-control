module
public import SingleControl.InjectScale
public import SingleControl.InjectPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform vorticity injection for scaled temporal amplitudes -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 290000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

variable {d ε : ℝ} {D : Set (Reset.Drive Ω d)} {ψ : Plane → ℝ}

/-- The heat path is built from the trace. The trace extension may depend
on the radius, but the spatial profile on the boundary is fixed. -/
theorem scaled_injection (dom : Domain Ω Γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hd : 0 < d) (hc : IsCompact D) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r^2 < d ∧
      ∀ {u : Plane → ℝ} {L : Lift Ω u} {a b : ℝ → ℝ},
      EqOn u ψ (frontier Ω) → Scaled L K r → Pulse r B a b →
      ∃ (P : ℝ → Scalar Ω) (G : ℝ → H Ω), WallPath 1 (r^2) 0 P G (fun t x => a t*u x) ∧ P 0 = 0 ∧
      ∀ {x : Scalar Ω}, ‖x‖ ≤ min 1 (ε/2) → ∀ F ∈ D,
      ∃ z H, Vorticity dom (r^2) x (fun t => F (d-r^2+t)) (fun t x => a t*u x) z H ∧
        ∀ t ∈ Icc 0 (r^2), ‖z t-P t‖ < ε := by
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  let K₀ := B * |C|
  have hk : 0 ≤ K₀ := by unfold K₀; positivity
  let M := 10*B^2*K
  have hM : 0 ≤ M := by unfold M; positivity
  have h := compact_injection dom hM (mul_nonneg hk (Real.sqrt_nonneg M)) hd hc he
  filter_upwards [h,self_mem_nhdsWithin] with r hr h₀
  have hr' : 0 < r := h₀
  refine ⟨hr.1,?_⟩
  intro u L a b hu hL ha
  obtain ⟨P,G,hp,hp₀,hz,hg⟩ := heat_profile dom hr' hL ha
  have hq := bounded_profile dom hr' hM hp hp₀ hz hg
  have ht (t : ℝ) (ht : t ∈ Icc 0 (r^2)) (x : Plane) (hx : x ∈ frontier Ω) :
      |a t*u x| ≤ K₀/r := by
    rw [hu hx,abs_mul]
    have hψx : |ψ x| ≤ |C| := (Real.norm_eq_abs _).symm.le.trans
      ((hC x hx.1).trans (le_abs_self _))
    exact (mul_le_mul (ha.value t ht) hψx (abs_nonneg _) (by positivity)).trans_eq
      (div_mul_eq_mul_div _ _ _)
  have hm := mixed_profile dom hr' hM hk hp hp₀ hz ht
  exact ⟨P,G,hp,hp₀,fun hx => hr.2 hp hp₀ hq hm hx⟩

end SingleControl.Injection
