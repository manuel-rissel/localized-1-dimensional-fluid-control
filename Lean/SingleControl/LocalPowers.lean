module
public import SingleControl.Localize
public import Boundary.DirichletTrace

/-! # Exact harmonic powers with trace confined to the chosen patch -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter SingleControl.Bracket Complex
open scoped Topology ContDiff ComplexConjugate

variable {Ω Γ E : Set Plane} (q : Local Ω E)

theorem Local.power_smooth (i : ℕ) : ContDiff ℝ ∞ (harmonicPower q.c i) :=
  Complex.imCLM.contDiff.comp (q.smooth.pow (i+1))

def Local.power (i : ℕ) : Switched.Stream :=
  ⟨harmonicPower q.c i,q.power_smooth i⟩

theorem Local.power_harmonic (dom : Domain Ω Γ) (i : ℕ) : (q.power i).Harmonic Ω := by
  apply Switched.Stream.harmonic_of_plane
  intro z hz
  have h := q.holo.analyticOnNhd (dom.isOpen.preimage plane.continuous) z hz
  exact (h.pow (i+1)).harmonicAt_im

theorem Local.power_zero (i : ℕ) (x : Plane) (hx : x ∈ frontier Ω) (he : x ∉ E) :
    (q.power i).ψ x = 0 := by
  change (q.c x ^ (i+1)).im = 0
  have hv : q.c x = ((q.c x).re : ℂ) := by apply Complex.ext <;> simp [q.zero x hx he]
  rw [hv,← ofReal_pow, ofReal_im]

theorem Local.cr (dom : Domain Ω Γ) (x : Plane) (hx : x ∈ closure Ω) :
    fderiv ℝ q.c x two = I * fderiv ℝ q.c x one := by
  have hd := q.smooth.continuous_fderiv (by simp)
  suffices h : EqOn (fun y => fderiv ℝ q.c y two) (fun y => I * fderiv ℝ q.c y one) Ω from
    h.closure (hd.clm_apply continuous_const)
      (continuous_const.mul (hd.clm_apply continuous_const)) hx
  intro y hy
  let z := plane.symm y
  have he : plane z = y := plane.apply_symm_apply y
  have hz : z ∈ plane ⁻¹' Ω := by rwa [mem_preimage,he]
  have h := (q.holo.differentiableAt
    ((dom.isOpen.preimage plane.continuous).mem_nhds hz)).hasFDerivAt
  let L := fderiv ℂ (q.c ∘ plane) z
  have h₁ := (h.restrictScalars ℝ).comp y plane.symm.hasFDerivAt
  have heq : (q.c ∘ plane) ∘ plane.symm = q.c := by
    funext w; simp only [Function.comp_apply,plane.apply_symm_apply]
  rw [heq] at h₁
  change fderiv ℝ q.c y two = I * fderiv ℝ q.c y one
  rw [h₁.fderiv]
  change L (plane.symm two) = I * L (plane.symm one)
  have ht : plane.symm two = I := by apply plane.injective; simp [two,plane]
  have ho : plane.symm one = 1 := by apply plane.injective; simp [one,plane]
  rw [ht,ho,show L I = I • L 1 by rw [← map_smul,smul_eq_mul,mul_one],smul_eq_mul]

theorem Local.weight_smooth : ContDiff ℝ ∞ (weight q.c) := by
  have h := (q.smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := one))
  have hr := Complex.reCLM.contDiff.comp h
  have hi := Complex.imCLM.contDiff.comp h
  unfold weight
  simp_rw [Complex.sq_norm,Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

theorem Local.coord_smooth : ContDiff ℝ ∞ (coordinate q.c) :=
  plane.contDiff.comp q.smooth

end SingleControl.Chart
