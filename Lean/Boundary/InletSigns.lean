module
public import Boundary.HarmonicHopf
public import Boundary.HarmonicStream
import Boundary.VectorEquiv

/-!
# Direction of the reversed pulses at the inlet endpoints

At a minimum on the wall, the Hopf estimate makes the gradient a
strictly positive multiple of the inward normal. Reversing the stream
field therefore points along the positive tangent. At a maximum the
same argument for the negative stream reverses this sign.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Filter Set
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

private theorem negative_ray {f : Plane → ℝ} {x : Plane} (hf : ContDiff ℝ ∞ f)
    (hz : f x = 0) {v : Vec} (hv : ⟪gradient f x,v⟫_ℝ < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f (x + t • (v 0,v 1)) < 0 := by
  have hneg : fderiv ℝ f x (v 0,v 1) < 0 := by
    rw [← PotentialData.deriv_pair]
    simpa [PiLp.inner_apply,Fin.sum_univ_two,Transit.dot,mul_comm] using hv
  have hp : HasDerivAt (fun s : ℝ => x + s • (v 0,v 1)) (v 0,v 1) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (v 0,v 1)).const_add x
  have hd := (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  filter_upwards [hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds hneg),
    self_mem_nhdsWithin] with t ht ht'
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,hz,sub_zero,smul_eq_mul] at ht
  exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from ht')))

/-- If the two unit gradients were not antipodal, moving against their
sum would make both functions negative. -/
private theorem inward_gradient {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) (hz : u (c.ξ y) = 0)
    (hn : gradient u (c.ξ y) ≠ 0) (hp : ∀ x ∈ Ω, 0 < u x) :
    -gradient u (c.ξ y) = ‖gradient u (c.ξ y)‖ • c.n y := by
  obtain ⟨ρ,hρ,hρ₀,_,he,hN⟩ := c.normal y hy
  let p := ‖gradient u (c.ξ y)‖⁻¹ • gradient u (c.ξ y)
  have hp₁ : ‖p‖ = 1 := by
    unfold p
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hsum : p + c.n y = 0 := by
    by_contra hne
    have hh := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_add_sq_real,hp₁,c.norm_normal hy] at hh
    let v := -(p + c.n y)
    have h₁ : ⟪p,v⟫_ℝ < 0 := by
      unfold v
      rw [inner_neg_right,inner_add_right,real_inner_self_eq_norm_sq,hp₁]
      linarith
    have h₂ : ⟪c.n y,v⟫_ℝ < 0 := by
      unfold v
      rw [inner_neg_right,inner_add_right,real_inner_self_eq_norm_sq,
        c.norm_normal hy,real_inner_comm]
      linarith
    unfold p at h₁
    rw [real_inner_smul_left] at h₁
    rw [hN,real_inner_smul_left] at h₂
    have h₃ := negative_ray hu hz (neg_of_mul_neg_right h₁ (inv_nonneg.mpr (norm_nonneg _)))
    have h₄ := negative_ray hρ hρ₀ (neg_of_mul_neg_right h₂ (inv_nonneg.mpr (norm_nonneg _)))
    have ht : Tendsto (fun t : ℝ => c.ξ y + t • (v 0,v 1)) (𝓝[>] 0) (𝓝 (c.ξ y)) := by
      have hc : Continuous (fun t : ℝ => c.ξ y + t • (v 0,v 1)) := by fun_prop
      simpa only [zero_smul,add_zero] using
        (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    obtain ⟨t,hw,ht₁,ht₂⟩ := ((ht.eventually he).and (h₃.and h₄)).exists
    exact ht₁.not_ge (hp _ (hw.mpr ht₂)).le
  rw [show c.n y = -p from eq_neg_of_add_eq_zero_right hsum,smul_neg]
  unfold p
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul]

private theorem minimum_sign {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5)
    (ht : vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hz : u (c.ξ y) = 0) (hn : gradient u (c.ξ y) ≠ 0)
    (hp : ∀ x ∈ Ω, 0 < u x) (a : Plane → ℝ)
    (ha : ∀ᶠ x in 𝓝 (c.ξ y), ContDiffAt ℝ ∞ a x ∧
      (x ∈ frontier Ω → a x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (a x) = x)) :
    0 < fderiv ℝ a (c.ξ y) (-Extension.field u (c.ξ y)) := by
  have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  have he : a ∘ c.ξ =ᶠ[𝓝 y] id := by
    filter_upwards [hξ.continuousAt.eventually ha,isOpen_Ioo.eventually_mem hy] with t he ht
    obtain ⟨hm,hv⟩ := he.2 (c.wall (c.image ht))
    exact c.inj hm ht hv
  have hder := (((ha.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt y hξ).unique ((hasDerivAt_id y).congr_of_eventuallyEq he))
  have hfield : vector (Extension.field u (c.ξ y)) = turn (gradient u (c.ξ y)) := by
    ext i
    fin_cases i <;> simp [vector,Extension.field]
  have hv : -Extension.field u (c.ξ y) = (‖gradient u (c.ξ y)‖/c.rate y) • deriv c.ξ y := by
    apply vectorEquiv.injective
    rw [map_neg,map_smul,vectorEquiv_apply,hfield,vectorEquiv_apply,ht,← map_neg,
      inward_gradient hu hy hz hn hp,map_smul,smul_smul,div_mul_cancel₀ _ (c.rate_pos y).ne']
  rw [hv,map_smul,hder,smul_eq_mul,mul_one]
  exact div_pos (norm_pos_iff.mpr hn) (c.rate_pos y)

/-- The reversed velocity points into the inlet at each of its two
endpoints, in any smooth local extension of the arclength coordinate. -/
theorem inlet_signs (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (s : Switched.Stream) (hl : s.Harmonic Ω)
    (he : s.ψ (c.ξ 1) < s.ψ (c.ξ 2) ∧ ∀ x ∈ frontier Ω,
      s.ψ (c.ξ 1) ≤ s.ψ x ∧ s.ψ x ≤ s.ψ (c.ξ 2))
    (y : ℝ) (hy : y = 1 ∨ y = 2) (a : Plane → ℝ)
    (ha : ∀ᶠ x in 𝓝 (c.ξ y), ContDiffAt ℝ ∞ a x ∧
      (x ∈ frontier Ω → a x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (a x) = x)) :
    0 < (3-2*y) * fderiv ℝ a (c.ξ y) (-Extension.field s.ψ (c.ξ y)) := by
  have h₁ : (1:ℝ) ∈ Ioo (0:ℝ) 5 := by constructor <;> norm_num
  have h₂ : (2:ℝ) ∈ Ioo (0:ℝ) 5 := by constructor <;> norm_num
  have hw₁ := c.wall (c.image h₁)
  have hw₂ := c.wall (c.image h₂)
  rcases hy with rfl | rfl
  · let u := fun x => s.ψ x - s.ψ (c.ξ 1)
    have hu : ContDiff ℝ ∞ u := s.smooth.sub contDiff_const
    have hf : fderiv ℝ u = fderiv ℝ s.ψ := by funext x; exact fderiv_sub_const _
    have hl' (x) (hx : x ∈ Ω) : planarLap u x = 0 := by
      rw [planarLap,hf]
      exact hl x hx
    have hz : u (c.ξ 1) = 0 := sub_self _
    obtain ⟨hn,hp⟩ := dom.harmonic_hopf hu hl' (fun x hx => sub_nonneg.mpr (he.2 x hx).1)
      ⟨_,hw₂,sub_pos.mpr he.1⟩ hw₁ hz
    have hm := minimum_sign hu h₁ (ht _ h₁) hz hn hp a ha
    rw [show (3:ℝ)-2*1 = 1 by norm_num,one_mul]
    simpa only [Extension.field,hf] using hm
  · let u := fun x => s.ψ (c.ξ 2) - s.ψ x
    have hu : ContDiff ℝ ∞ u := contDiff_const.sub s.smooth
    have hf : fderiv ℝ u = -fderiv ℝ s.ψ := by funext x; exact fderiv_const_sub _
    have hl' (x) (hx : x ∈ Ω) : planarLap u x = 0 := by
      rw [planarLap,hf,fderiv_neg]
      simp only [neg_apply,← neg_add,hl x hx,neg_zero]
    have hz : u (c.ξ 2) = 0 := sub_self _
    obtain ⟨hn,hp⟩ := dom.harmonic_hopf hu hl' (fun x hx => sub_nonneg.mpr (he.2 x hx).2)
      ⟨_,hw₁,sub_pos.mpr he.1⟩ hw₂ hz
    have hm := minimum_sign hu h₂ (ht _ h₂) hz hn hp a ha
    have hv : Extension.field u (c.ξ 2) = -Extension.field s.ψ (c.ξ 2) := by
      simp [Extension.field,hf]
    rw [hv,neg_neg] at hm
    rw [show (3:ℝ)-2*2 = -1 by norm_num,map_neg,neg_one_mul,neg_neg]
    exact hm

end LocalizedBoundary
