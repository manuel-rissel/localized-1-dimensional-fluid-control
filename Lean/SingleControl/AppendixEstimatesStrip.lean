module
public import SingleControl.AppendixEstimatesStream

/-! Sharp powers of the width for the potential and the inverse curl.
Both estimates hold also for nonsmooth bounded vorticity. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane}
local notation "ν" => volume.restrict Ω


theorem potential (dom : Domain Ω Γ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ q B : ℝ, 0 ≤ q → 0 ≤ B → ∀ z : Scalar Ω, (∀ᵐ x ∂ν, |z x| ≤ B) →
        (∀ᵐ x ∂ν, q < wallDist Ω x → z x = 0) →
        ∀ᵐ x ∂ν, |stream dom z x| ≤ min (C * B * q^2) (L * B * q * wallDist Ω x) := by
  obtain ⟨p,hp,hp₀,hl,hpos,hn⟩ := dom.torsion
  obtain ⟨K,c,hK,hc,ht⟩ := dom.wall_coercive hp hp₀ hpos hn
  obtain ⟨C,hC,hqdr⟩ := Reversal.quadratic dom hp hp₀ hl hK hc ht
  obtain ⟨L,hL,hlin⟩ := dom.layer_potential
  refine ⟨4*C,2*L,by positivity,by positivity,?_⟩
  intro q B hq hB z hz hout
  have he : ∀ᵐ x ∂ν, q < wallDist Ω x → |z x| ≤ 0 := by
    filter_upwards [hout] with x hx h using by rw [hx h,abs_zero]
  obtain ⟨f,w,hw,hf⟩ := layer_approx dom hq hB (le_refl 0) z hz he
  have hbound (n : ℕ) : ∀ᵐ x ∂ν,
      |stream dom (w n) x| ≤ min (4*C*B*q^2) (2*L*B*q*wallDist Ω x) := by
    obtain ⟨hs,he',hi,ho⟩ := hf n
    obtain ⟨u,hu,hwall,H,hv⟩ := smooth_load dom hs he'
    have hi' : ∀ x ∈ Ω, |planarLap u x| ≤ B := fun x hx => H x hx ▸ hi x hx
    have ho' : ∀ x ∈ Ω, 2*q < wallDist Ω x → |planarLap u x| ≤ 0 :=
      fun x hx h => H x hx ▸ ho x hx h
    have h₁ := hqdr (2*q) B 0 (by positivity) hB (le_refl _) u hu hwall hi' ho'
    have h₂ := hlin (2*q) B 0 (by positivity) hB (le_refl _) u hu hwall hi' ho'
    filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with x he'' hx
    rw [he'']
    exact le_min ((h₁ x hx).trans_eq (by ring)) ((h₂ x hx).trans_eq (by ring))
  have hv := ((stream dom).continuous.tendsto z).comp hw
  obtain ⟨σ,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hbound] with x hx hb
  exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hb (σ n))

theorem strip (dom : Domain Ω Γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ q B : ℝ, 0 ≤ q → 0 ≤ B → ∀ z : Scalar Ω, (∀ᵐ x ∂ν, |z x| ≤ B) →
        (∀ᵐ x ∂ν, q < wallDist Ω x → z x = 0) →
        ∀ᵐ x ∂ν, ‖curlVelocity dom z x‖ ≤ C * q * B := by
  obtain ⟨C,hC,hv⟩ := dom.thin_velocity
  refine ⟨C,hC,?_⟩
  intro q B hq hB z hz hout
  have he : ∀ᵐ x ∂ν, q < wallDist Ω x → |z x| ≤ 0 := by
    filter_upwards [hout] with x hx h using by rw [hx h,abs_zero]
  filter_upwards [hv q B 0 hq hB (le_refl _) z hz he] with x hx
  exact hx.trans_eq (by ring)

end SingleControl.AppendixEstimates.Wall
