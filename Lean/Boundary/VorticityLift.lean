module
public import Boundary.GreenFormula
public import Boundary.SmoothCutoff
public import Boundary.FirstStream

/-!
# A fixed smooth lift for the vorticity trace

Extend the inlet trace v/L from the controlled arc and cut it off outside
a neighbourhood of the fluid. Applying the flux formula in each coordinate
direction gives both weak derivatives and the boundary term for every
amplitude of the second signal.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

structure VorticityLift (c : Chart Ω Γ) where
  ζ : Plane → ℝ
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  inlet : ∀ y ∈ Ioo (0:ℝ) 5, ζ (c.ξ y) = GatePair.trace y / c.L
  outer : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Icc (1:ℝ) 4 → ζ x = 0
  value : Scalar Ω
  grad : Fin 2 → Scalar Ω
  value_ae : ⇑value =ᵐ[volume.restrict Ω] ζ
  grad_ae : ∀ i, ⇑(grad i) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ ζ x (axis i)
  trace : ∀ d : ℝ, VorticityTrace c d (d • value) (fun i => d • grad i)

omit spatialPair in
private theorem axis_div {ζ q : Plane → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hq : ContDiff ℝ ∞ q)
    (d : ℝ) (i : Fin 2) (x : Plane) :
    Green.div (fun z => q z • ((d * ζ z) • axis i)) x =
      d * ζ x * fderiv ℝ q x (axis i) + d * fderiv ℝ ζ x (axis i) * q x := by
  have hd := (hq.differentiable (by simp) x).hasFDerivAt.smul
    (((hζ.differentiable (by simp) x).hasFDerivAt.const_mul d).smul_const (axis i))
  have he : fderiv ℝ (fun z => q z • ((d * ζ z) • axis i)) x = _ := hd.fderiv
  rw [Green.div,he]
  fin_cases i <;> simp [axis] <;> ring

theorem Domain.vorticity_lift (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) :
    Nonempty (VorticityLift c) := by
  have h0 (y : ℝ) (hy : y ∉ Icc (1:ℝ) 4) : GatePair.trace y = 0 :=
    GatePair.trace_off y (fun h => hy ⟨h.1.le, by linarith [h.2]⟩)
  obtain ⟨v,hv,hi,ho⟩ := c.extend_trace (GatePair.trace_smooth.div_const c.L)
    (fun y hy => by rw [h0 y hy, zero_div])
  obtain ⟨ζ,hζ,hk,_,he,_⟩ := smooth_restriction dom.bounded.isCompact_closure
    isOpen_univ (subset_univ _) hv.contDiffOn
  have inlet (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) : ζ (c.ξ y) = GatePair.trace y / c.L :=
    (he (c.wall (c.image hy)).1).trans (hi y hy)
  have outer (x : Plane) (hx : x ∈ frontier Ω) (h : x ∉ c.ξ '' Icc (1:ℝ) 4) :
      ζ x = 0 := by
    by_cases hm : x ∈ c.ξ '' Ioo (0:ℝ) 5
    · obtain ⟨y,hy,rfl⟩ := hm
      rw [inlet y hy, h0 y (fun h' => h (mem_image_of_mem _ h')), zero_div]
    · exact (he hx.1).trans (ho x hx hm).self_of_nhds
  have hm : MemLp ζ 2 (volume.restrict Ω) := hζ.continuous.memLp_of_hasCompactSupport hk
  let D (i : Fin 2) := fun x => fderiv ℝ ζ x (axis i)
  have hd (i : Fin 2) : MemLp (D i) 2 (volume.restrict Ω) :=
    ((hζ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  let u := hm.toLp ζ
  let G (i : Fin 2) := (hd i).toLp (D i)
  refine ⟨⟨ζ,hζ,hk,inlet,outer,u,G,hm.coeFn_toLp,fun i => (hd i).coeFn_toLp,?_⟩⟩
  intro d i q hq hqk
  let X (z : Plane) := (d * ζ z) • axis i
  let g (y : ℝ) := c.n y i * (d * GatePair.trace y)
  have hx : ContDiff ℝ ∞ X := (contDiff_const.mul hζ).smul contDiff_const
  have hg : ContinuousOn g (Ioo 0 5) :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn c.normal_smooth.continuousOn).mul
      (continuous_const.mul GatePair.trace_smooth.continuous).continuousOn
  have hp (y : ℝ) (hy : y ∉ Icc (1:ℝ) 4) : g y = 0 := by simp [g,h0 y hy]
  have hf (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
      Transit.dot (c.n y 0,c.n y 1) (X (c.ξ y)) = g y / c.rate y := by
    by_cases hi : y ∈ Ioo (1:ℝ) 2
    · rw [c.rate_inlet y (Ioo_subset_Icc_self hi)]
      fin_cases i <;> simp [X,g,Transit.dot,axis,inlet y hy,div_eq_mul_inv] <;> ring
    fin_cases i <;> simp [X,g,Transit.dot,axis,inlet y hy,GatePair.trace_off y hi]
  have hout (x : Plane) (h : x ∈ frontier Ω) (h' : x ∉ c.ξ '' Icc (1:ℝ) 4) :
      ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧
        (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) ∧ fderiv ℝ ρ x (X x) = 0 := by
    obtain ⟨ρ,hρ,_,hn,hs⟩ := dom.smooth x h
    exact ⟨ρ,hρ,hn,hs,by simp [X,outer x h h']⟩
  refine Eq.trans (integral_congr_ae ?_) ((Green.formula dom ht hx hg hp hf hout q hq hqk).trans ?_)
  · filter_upwards [Lp.coeFn_smul d u, Lp.coeFn_smul d (G i), hm.coeFn_toLp,
      (hd i).coeFn_toLp] with x hu hG h1 h2
    change u x = ζ x at h1
    change G i x = D i x at h2
    rw [hu,hG,Pi.smul_apply,Pi.smul_apply,h1,h2]
    exact (axis_div hζ hq d i x).symm
  · simp only [g,mul_assoc]

/-- Removing the fixed lift is equivalent to imposing the homogeneous
trace on the remainder. The identity holds against all ambient tests. -/
theorem VorticityLift.add_zero_trace (l : VorticityLift c) (d : ℝ) (z : Scalar Ω)
    (D : Fin 2 → Scalar Ω) :
    VorticityTrace c d (z + d • l.value) (fun i => D i + d • l.grad i) ↔
      VorticityTrace c 0 z D := by
  have eq (i : Fin 2) (q : Plane → ℝ) (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
      (∫ x in Ω, (z + d • l.value : Scalar Ω) x * fderiv ℝ q x (axis i) +
        (D i + d • l.grad i : Scalar Ω) x * q x) =
      (∫ x in Ω, z x * fderiv ℝ q x (axis i) + D i x * q x) +
        (∫ y in Ioo (0:ℝ) 5, q (c.ξ y) * c.n y i * (d * GatePair.trace y)) := by
    have h₁ : MemLp (fun x => fderiv ℝ q x (axis i)) 2 (volume.restrict Ω) :=
      ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hk.fderiv_apply ℝ (axis i))
    have h₂ : MemLp q 2 (volume.restrict Ω) := hq.continuous.memLp_of_hasCompactSupport hk
    have hi (a b : Scalar Ω) :
        Integrable (fun x => a x * fderiv ℝ q x (axis i) + b x * q x) (volume.restrict Ω) :=
      ((Lp.memLp a).integrable_mul h₁).add ((Lp.memLp b).integrable_mul h₂)
    rw [← l.trace d i q hq hk, ← integral_add (hi z (D i)) (hi (d • l.value) (d • l.grad i))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add z (d • l.value), Lp.coeFn_add (D i) (d • l.grad i)]
      with x hx hy
    rw [hx,hy,Pi.add_apply,Pi.add_apply,add_mul,add_mul,add_add_add_comm]
  constructor <;> intro h i q hq hk
  · have H := h i q hq hk
    rw [eq i q hq hk, add_eq_right] at H
    simpa only [zero_mul, mul_zero, integral_zero] using H
  · rw [eq i q hq hk,h i q hq hk]
    simp

end LocalizedBoundary
