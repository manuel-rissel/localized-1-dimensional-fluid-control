module
public import Boundary.ActiveShift
public import Boundary.ControlTime
public import Boundary.SmoothBackground
public import Boundary.BackgroundResidual

/-!
# Restoring the controlled velocity

Adding the two prescribed backgrounds restores the boundary data.
The load cancels the extra spatial terms in the momentum equation.
The time terms are derivatives of products with the test function
and have zero integral.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}

theorem TraceLifts.recover_segment (l : TraceLifts w) {A B : Background Ω}
    (hA : A.j = l.velocity.first)
    (hB : B.j.val = l.velocity.second.val +
      (reconstruction w.mean.dom.curl_bijective l.scalar.value).val)
    (m : Action A) (n : Action B) {ν b D : ℝ} (hD : 0 < D) {α β : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) {F J : ℝ → H Ω}
    (hf : MemLp J 2 (volume.restrict (Icc 0 D))) {x : X Ω}
    {a : EnergyVelocity Ω ν D (val Ω x) J} (p : CurlPath a)
    (he : ∀ t ∈ Icc (0:ℝ) D, J t = F (b+t) +
      m.load n ν (α (b+t)) (β (b+t)) (deriv α (b+t)) (deriv β (b+t))
        (w.mean.dom.tangent (p.z t))) :
    ∃ s : ScalarSegment l ν b (b+D) F x α β, s.z = (fun t => p.z (t-b)) := by
  let z := fun t => p.z (t-b)
  have hsub : MapsTo (fun t => t-b) (Icc b (b+D)) (Icc 0 D) := by
    rintro t ⟨hl,hu⟩
    exact ⟨sub_nonneg.mpr hl,sub_le_iff_le_add.mpr (hu.trans_eq (add_comm b D))⟩
  obtain ⟨G,hG,htr,hm⟩ := p.translated w.mean.dom hD hf c b
  refine ⟨⟨z,G,?_,p.continuous.comp (continuous_id.sub continuous_const).continuousOn hsub,
    hG,htr,?_⟩,rfl⟩
  · unfold z
    rw [sub_self]
    exact (p.value 0 (left_mem_Icc.mpr hD.le) x a.initial.symm).symm
  intro φ hφ hk hs hd χ hχ hc hχs
  let v := fun t => w.mean.dom.tangent (z t)
  let R := fun t => ∫ y in Ω, residual ν ((v t).val 0) (v t) (J (t-b)) φ χ t y
  have hR : IntegrableOn R (Ioo b (b+D)) ∧ (∫ t in Ioo b (b+D), R t) = 0 :=
    hm φ hφ hk hs hd χ hχ hc hχs
  let d := fun (γ : ℝ → ℝ) (t : ℝ) => deriv χ t * γ t + χ t * deriv γ t
  let u := forcePair (A.j.val 0) φ
  let q := forcePair (B.j.val 0) φ
  obtain ⟨hiα,hα⟩ := control_time hχ hc hχs ha
  obtain ⟨hiβ,hβ⟩ := control_time hχ hc hχs hb
  have hz : (∫ t in Ioo b (b+D), R t - (d α t * u + d β t * q)) = 0 := by
    have hi : IntegrableOn (fun t => d α t * u + d β t * q) (Ioo b (b+D)) :=
      (hiα.mul_const u).add (hiβ.mul_const q)
    rw [integral_sub hR.1 hi]
    unfold d
    rw [integral_add (hiα.mul_const u) (hiβ.mul_const q),integral_mul_const,integral_mul_const,
      hR.2,hα,hβ,zero_mul,zero_mul,add_zero,sub_zero]
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := he (t-b) (hsub (Ioo_subset_Icc_self ht))
  rw [add_sub_cancel] at ht'
  unfold R
  rw [ht']
  exact m.residual_add n ν α β t (v t) (l.motion α β z t) (l.motion_eq hA hB α β z t)
    (F t) hφ hk hs χ

end LocalizedBoundary
