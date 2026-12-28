module
public import SingleControl.Theorems.IntegratedCurlMixed
import Mathlib.Tactic.Positivity

/-! # Uniform strong stability including the viscosity difference -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

theorem penalty_curl (dom : Domain Ω Γ) (hT : 0 ≤ T)
    (p : CurlPath u) (q : CurlPath v) :
    penalty x y F G T + (ν-μ)^2 ≤ (Reset.curlConstant dom ^ 2 + 1) *
      (‖p.z 0-q.z 0‖^2 + cost (F-G) 0 T + (ν-μ)^2) := by
  obtain ⟨w,hw,h₁⟩ := initial_value p hT
  obtain ⟨z,hz,h₂⟩ := initial_value q hT
  have h := kinetic_le dom (w-z)
  rw [map_sub,map_sub,hw,hz,h₁,h₂] at h
  have hA : 1 ≤ Reset.curlConstant dom ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
  unfold penalty
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add
    (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
    (le_mul_of_one_le_left (cost_nonneg _ _ _) hA)) (le_mul_of_one_le_left (sq_nonneg _) hA)

private theorem combine {z f e A B D M d g r : ℝ}
    (hz : 0 ≤ z) (hf : 0 ≤ f) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hd : d ≤ D * (z+f+e)) (hg : g ≤ M)
    (hr : r ≤ z + (A*(f+d) + B*e*g)) :
    r ≤ (1 + (A*(1+D) + B*M)) * (z+f+e) := by
  let W := z+f+e
  have h₁ : z ≤ W := (le_add_of_nonneg_right hf).trans (le_add_of_nonneg_right he)
  have h₂ : f ≤ W := (le_add_of_nonneg_left hz).trans (le_add_of_nonneg_right he)
  have h₃ : e ≤ W := le_add_of_nonneg_left (add_nonneg hz hf)
  have h₄ : B*e*g ≤ B*W*M := (mul_le_mul_of_nonneg_left hg (mul_nonneg hB he)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hB) hM)
  exact hr.trans ((add_le_add h₁ (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₂ hd) hA) h₄)).trans_eq (by unfold W; ring))

/-- On a common time horizon and viscosity range the strong solution
estimate uses initial enstrophy, squared force norm and squared viscosity
error. The second trajectory is the bounded reference. -/
theorem uniform_strong (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {T ν μ : ℝ}, 0 < T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} {v : EnergyVelocity Ω μ T y G},
      MemLp G 2 (volume.restrict (Icc 0 T)) → cost G 0 T ≤ R →
      ∀ q : CurlPath v, ‖q.z 0‖^2 ≤ E →
      ∀ {x : H Ω} {F : ℝ → H Ω} {u : EnergyVelocity Ω ν T x F},
      MemLp F 2 (volume.restrict (Icc 0 T)) → ∀ (p : CurlPath u) (t : ℝ), t ∈ Icc 0 T →
      ‖p.z t-q.z t‖^2 + κ/2 * cost (p.G-q.G) 0 t ≤ C *
        (‖p.z 0-q.z 0‖^2 + cost (F-G) 0 T + (ν-μ)^2) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨D,hD,h⟩ := uniform_mixed dom l hκ H₀ hE hR
  let A := LocalizedBoundary.curlConstant Ω K (κ/2)
  let M := (E + κ⁻¹ * R) / κ
  let N := (D+D^2)*(Reset.curlConstant dom ^ 2 + 1)
  have hA : 0 ≤ A := curlConstant_nonneg _ _ _
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨1 + (A*(1+N) + (κ/2)⁻¹*M),by positivity,?_⟩
  intro T ν μ hT hH hν hμ y G v hg hr q he x F u hf p t ht
  have hm := (h hT hH hν hμ hg hr q he u hf).mixed_le
  have hn := mul_le_mul_of_nonneg_left (penalty_curl dom hT.le p q)
    (add_nonneg hD (sq_nonneg D))
  rw [← mul_assoc (D+D^2)] at hn
  exact combine (sq_nonneg _) (cost_nonneg _ _ _) (sq_nonneg _) hA
    (inv_nonneg.mpr (half_pos hκ).le) hM (hm.trans hn)
    (gradient_bound dom hκ hμ hT q hg he hr)
    (evolution_variable dom l hκ hν hf hg p q ht)

end SingleControl.Theorems.IntegratedCurl
