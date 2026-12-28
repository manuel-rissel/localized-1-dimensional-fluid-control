module
public import SingleControl.InjectMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Testing the incoming mass at the physical scale -/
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


theorem lower_mass (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ) (hf : Depth Ω f)
    (hm : flux Ω ψ f ≠ 0) (hM : 0 ≤ M) :
    ∃ L > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q : Scalar Ω, UnitHeat Ω ψ M r q →
      L ≤ ∫ y in Ω, q y := by
  obtain ⟨φ,hφ,h₀,h₁,hk⟩ := cutoff_shape
  obtain ⟨D,hD,hd⟩ := cutoff_bound hφ hk
  obtain ⟨C,hC,hc⟩ := laplace_bound dom hf hφ hk
  let m := flux Ω ψ f
  have hm' : 0 < |m| := abs_pos.mpr hm
  obtain ⟨K,hK,ht⟩ := choose_large (by positivity : 0 ≤ C*M) (by positivity : 0 < (|m|/2)^2)
  refine ⟨(|m|/2)/(K*D),by positivity,?_⟩
  filter_upwards [(shrink hK).eventually hc,self_mem_nhdsWithin] with r hh hr
  have hr' : 0 < r := hr
  have hl := mul_pos hK hr'
  let θ := test φ (K*r) f
  have hs : ContDiff ℝ ∞ θ := contDiff_const.smul (section_smooth hφ hf.smooth _)
  have hu : HasCompactSupport θ := hf.compact.comp_left
    (g := fun z => K*r * φ (z/(K*r))) (by simp [h₀])
  have hw (y : Plane) (hy : y ∈ frontier Ω) : θ y = 0 := by
    change K*r*φ (f y/(K*r)) = 0
    simp [hf.zero _ hy,h₀]
  let x := continuous_mem dom hs.continuous
  let y := continuous_mem dom (divergence_smooth (smooth_gradient hs)).continuous
  intro q hq
  obtain ⟨u,a,P,G,hw',ha,hp,hp₀,he,_,hq₀,hq⟩ := hq
  have h := test_error dom hψ hp hp₀ hw' hr' hs hu hw x.coeFn_toLp y.coeFn_toLp he
  rw [hq,ha,show wallIntegral Ω ψ (gradient θ) = m from test_wall dom hf hφ h₁ hψ hl] at h
  have h₄ : ‖y.toLp (divergence (gradient θ))‖^2 * M * r^3 ≤ (|m|/2)^2*r^2 := by
    calc
      _ ≤ C/(K*r)* M*r^3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hh _ y.coeFn_toLp) hM) (by positivity)
      _ = C*M/K*r^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  refine lower_algebra hr' hK hD (h.trans h₄) (pairing_mass dom hq₀ ?_)
  filter_upwards [x.coeFn_toLp] with z hz
  rw [hz]
  change |K*r * φ (f z/(K*r))| ≤ K*r*D
  rw [abs_mul,abs_of_pos hl]
  exact mul_le_mul_of_nonneg_left (hd _) hl.le

end SingleControl.Injection
