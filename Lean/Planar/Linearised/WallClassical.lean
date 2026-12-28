module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallSmooth
public import Planar.Linearised.WallDerivativePointwise

/-! # The classical vorticity equation up to the wall

Evaluate the derivative in H² at each point of the closed region.
The scalar state and its reconstructed velocity are the same physical
fields as in the integral equation. Continuity identifies both terms
of the equation even on the boundary.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 900000

private theorem gradient_pairing (q : Plane → ℝ) (x y : Plane) :
    ⟪gradient q x, WithLp.toLp 2 ![y.1,y.2]⟫_ℝ = fderiv ℝ q x y := by
  have he : y.1 • ((1,0) : Plane) + y.2 • ((0,1) : Plane) = y := by ext <;> simp
  have h := congrArg (fderiv ℝ q x) he
  rw [map_add,map_smul,map_smul] at h
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, gradient_zero, gradient_one]
  rw [mul_comm,mul_comm (fderiv ℝ q x (0,1))]
  exact h

include hv in
theorem correction_continuous (t : I) {u : Plane → Plane} (hu : Continuous u) :
    Continuous (fun z => fderiv ℝ (planarCurl (V t)) z (u z)) := by
  have h : ContDiff ℝ ∞ (planarCurl (V t)) :=
    (moving_curl hv).comp ((contDiff_const (c := (t:ℝ))).prodMk contDiff_id)
  exact (h.continuous_fderiv (by simp)).clm_apply hu

theorem correction_pointwise (t : I) (v : State dom 2) {u : Plane → Plane}
    (hu : Continuous u) (he : ∀ᵐ z ∂μΩ, curlVelocity dom (scalar dom 2 v) z =
      WithLp.toLp 2 ![(u z).1,(u z).2]) :
    values dom ((A.correction hv 2).op t v) =
      WallData.restrictTo dom (correction_continuous hv t hu) := by
  apply values_eq dom
  rw [A.correction_scalar]
  refine (A.formula t _).trans ?_
  filter_upwards [he] with z hz
  rw [hz]
  exact gradient_pairing _ _ _

theorem classical_initial (x : Smooth) (g : C(I,Scalar Ω)) (s : I) (f : Smooth)
    (hf : ⇑(A.solution (scalar dom 0 (ofSmooth dom 0 x)) g (s,s)) =ᵐ[μΩ] f.val) :
    EqOn f.val x.val (closure Ω) := by
  have hi : A.solution (scalar dom 0 (ofSmooth dom 0 x)) g (s,s) =
      scalar dom 0 (ofSmooth dom 0 x) :=
    (A.flow.transport.equation_A_17 A.N _ g s).initial A.flow.laws
  rw [hi] at hf
  have h := hf.symm.trans (scalar_ae dom 0 x)
  have hc := (Sobolev.smooth f).continuous
  have hd := (Sobolev.smooth x).continuous
  exact (Measure.eqOn_open_of_ae_eq h dom.isOpen hc.continuousOn hd.continuousOn).closure hc hd

variable {b : ℝ → Smooth}

include hv in
theorem classical_derivative (x : Smooth) (hb : SmoothCurve dom S b) (s : I)
    (f : ℝ → Smooth) (k : ℝ → Plane → Plane)
    (hf : ∀ t : I, ⇑(A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t))
      =ᵐ[μΩ] (f t).val)
    (hk : ∀ t : I, ∀ᵐ z ∂μΩ, curlVelocity dom
      (A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t)) z =
        WithLp.toLp 2 ![(k t z).1,(k t z).2])
    (t : I) (hc : Continuous (k t)) (z : Plane) (hz : z ∈ closure Ω) :
    HasDerivWithinAt (fun r => (f r).val z)
      ((b t).val z - fderiv ℝ (planarCurl (V t)) z (k t z) -
        fderiv ℝ (f t).val z (V t z)) (Icc 0 S) t := by
  have he (m : ℕ) (r : I) : A.orbit hv x hb s m r = ofSmooth dom m (f r) := by
    apply scalar_injective dom m
    rw [A.orbit_scalar,Kernel.clip_eq]
    exact Lp.ext ((hf r).trans (scalar_ae dom m (f r)).symm)
  have hk' : ∀ᵐ y ∂μΩ, curlVelocity dom (scalar dom 2 (A.orbit hv x hb s 2 t)) y =
      WithLp.toLp 2 ![(k t y).1,(k t y).2] := by
    rw [A.orbit_scalar, Kernel.clip_eq]
    exact hk t
  let L := ContinuousMap.evalCLM ℝ (M := ℝ) (⟨z,hz⟩ : WallData.region dom)
  have hd := (values dom).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
    (A.orbit_derivative hv x hb s 2 t t.property)
  rw [Kernel.clip_eq,(values dom).map_sub,(values dom).map_sub,values_smooth,
    A.correction_pointwise hv t _ hc hk',he 3 t,A.advection_pointwise] at hd
  have hh := L.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hd
  have heval (r : I) : (f r).val z = L (values dom (A.orbit hv x hb s 2 r)) := by
    rw [he,values_smooth]
    rfl
  exact hh.congr (fun r hr => heval ⟨r,hr⟩) (heval t)

include hv in
/-- Jointly smooth vorticity and inverse curl solve the pointwise equation
on the entire closed slab, starting at an arbitrary prescribed time. -/
theorem classical_solution (x : Smooth) (hb : SmoothCurve dom S b) (s : I) :
    ∃ (f : ℝ → Smooth) (k : ℝ → Plane → Plane),
      (∀ t : I, ⇑(A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t))
        =ᵐ[μΩ] (f t).val) ∧
      SmoothCurve dom S f ∧
      ContDiffOn ℝ ∞ (curveValue f) (Icc 0 S ×ˢ closure Ω) ∧
      (∀ t : I, ∀ᵐ z ∂μΩ, curlVelocity dom
        (A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t)) z =
          WithLp.toLp 2 ![(k t z).1,(k t z).2]) ∧
      ContDiffOn ℝ ∞ (Function.uncurry k) (Icc 0 S ×ˢ closure Ω) ∧
      EqOn (f s).val x.val (closure Ω) ∧
      ∀ t : I, ∀ z ∈ closure Ω, HasDerivWithinAt (fun r => (f r).val z)
        ((b t).val z - fderiv ℝ (planarCurl (V t)) z (k t z) -
          fderiv ℝ (f t).val z (V t z)) (Icc 0 S) t := by
  let w := fun r => A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb)
    (s,A.flow.transport.clip r)
  have hw (m : ℕ) : ∃ v : ℝ → State dom m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar dom m (v t) = w t :=
    ⟨A.orbit hv x hb s m,A.orbit_smooth hv x hb s m,fun t _ => A.orbit_scalar hv x hb s m t⟩
  obtain ⟨f,hf,he⟩ := smooth_curve dom w hw
  obtain ⟨k,hu,hk,hc⟩ := velocity_curve dom w hw
  have hf' (t : I) : ⇑(A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t))
      =ᵐ[μΩ] (f t).val := by simpa only [w,Kernel.clip_eq] using he t t.property
  have hk' (t : I) : ∀ᵐ z ∂μΩ, curlVelocity dom
      (A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t)) z =
        WithLp.toLp 2 ![(k t z).1,(k t z).2] := by
    simpa only [w,Kernel.clip_eq] using hu t t.property
  exact ⟨f,k,hf',hf,hf.joint,hk',hk,A.classical_initial x _ s _ (hf' s),
    fun t => A.classical_derivative hv x hb s f k hf' hk' t (hc t).continuous⟩

end Planar.Linearised.Wall.Operators
