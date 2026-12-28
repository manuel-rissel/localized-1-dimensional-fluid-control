module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.QuadraticTrace
public import Planar.WallMoments
public import Boundary.StreamExtrema

/-!
# Quadratic trace tests and the last boundary condition

The algebra of Lemma 6.2, the polarization of the constrained range formula, and the
boundary test in the moment criterion for the curl range. The wall parametrization and the
coordinate calculation adapt the private arguments in Boundary.StreamExtrema.
The concentration of wall traces under linear constraints, the
Green identity for the convection term and the interaction rule remain
explicit inputs.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

section Quadratic
variable {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]

/-- The consequence of the constrained range formula used here. When Y is finite dimensional,
the kernel of each map A has finite codimension. -/
def QuadraticRange (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) : Prop :=
  ∀ (A : V →ₗ[ℝ] Y) (y : Y), ∃ u, A u = 0 ∧ Q u u = y

/-- Cancel both cross terms with a single linear constraint. The two
resulting vectors are admissible and have the prescribed midpoint. -/
theorem admissible_split (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (hq : QuadraticRange Q) (x : V) :
    ∃ u v : V, Q u u = 0 ∧ Q v v = 0 ∧ u + v = x + x := by
  obtain ⟨y,hxy,hy⟩ := hq (Q x + Q.flip x) (-Q x x)
  change Q x y + Q y x = 0 at hxy
  refine ⟨x+y,x-y,?_,?_,by abel⟩
  · rw [map_add Q,LinearMap.add_apply,map_add,map_add,hy]
    rw [show Q x x + Q x y + (Q y x + -Q x x) = Q x y + Q y x by abel,hxy]
  · rw [map_sub Q,LinearMap.sub_apply,map_sub,map_sub,hy]
    rw [show Q x x - Q x y - (Q y x - -Q x x) = -(Q x y + Q y x) by abel,hxy,neg_zero]

/-- The polarization formula. Admissible fields suffice in the interaction rule,
even when the field of interest is not admissible. -/
theorem all_convections {H : Type*} [AddCommGroup H] [Module ℝ H]
    (E : Submodule ℝ H) (B : V →ₗ[ℝ] V →ₗ[ℝ] H)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (hq : QuadraticRange Q)
    (hi : ∀ u v, Q u u = 0 → B u v + B v u ∈ E)
    (x : V) : B x x ∈ E := by
  obtain ⟨u,v,hu,hv,hx⟩ := admissible_split Q hq x
  have ht : B (u+v) x + B x (u+v) ∈ E := by
    rw [map_add,LinearMap.add_apply,map_add,add_add_add_comm]
    exact E.add_mem (hi u x hu) (hi v x hv)
  rw [hx,map_add,LinearMap.add_apply,map_add] at ht
  have h := E.smul_mem (1/4 : ℝ) ht
  rw [← two_smul ℝ (B x x),← two_smul ℝ,smul_smul,smul_smul,
    show (1/4 : ℝ) * 2 * 2 = 1 by norm_num,one_smul] at h
  exact h

end Quadratic

variable {Ω Γ : Set Plane}

/-- The restricted convection map B has domain T = E(D) of localized fields.
The vector Q u u gives the quadratic moments of the tangential trace,
and coeff p is the row of coefficients of the rigid field for p.
The normal factor in the last condition absorbs the length of the
gradient of the defining function. -/
structure TraceData (E : Submodule ℝ (X Ω)) where
  T : Submodule ℝ (X Ω)
  available : T ≤ E
  n : ℕ
  B : T →ₗ[ℝ] T →ₗ[ℝ] X Ω
  Q : T →ₗ[ℝ] T →ₗ[ℝ] (Fin n → ℝ)
  coeff : Four → (Fin n → ℝ) →ₗ[ℝ] ℝ
  wall : Set (Fin n → ℝ)
  inhabited : wall.Nonempty
  detects : ∀ L : (Fin n → ℝ) →L[ℝ] ℝ, ‖L‖ = 1 → ∃ b ∈ wall, 0 < L b
  concentrate : Concentrates Q wall
  green : ∀ (p : Four) (u : T), 2 * pairing p (B u u) = coeff p (Q u u)
  localize : ∀ u : T, (∀ p, pairing p (B u u) = 0) → B u u ∈ T
  interact : ∀ u v : T, u.val ∈ E → v.val ∈ E → B u u ∈ E → B u v + B v u ∈ E
  normals : ∀ x ∈ frontier Ω, ∃ (ρ : Plane → ℝ) (b : Fin n → ℝ),
    ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) ∧
    ∀ p : Four, fderiv ℝ ρ x (Extension.field p.eval x) = coeff p b

variable {E : Submodule ℝ (X Ω)}

/-- The constrained trace values needed for both the admissible split
and the final classification. -/
theorem TraceData.full (d : TraceData E) : QuadraticRange d.Q :=
  range_of_concentration d.Q d.wall d.inhabited d.detects d.concentrate

theorem TraceData.convection (d : TraceData E) (x : d.T) : d.B x x ∈ E := by
  refine all_convections E d.B d.Q d.full ?_ x
  intro u v hu
  refine d.interact u v (d.available u.property) (d.available v.property)
    (d.available (d.localize u ?_))
  intro p
  have h := d.green p u
  rw [hu,map_zero] at h
  linarith

/-- Constant tangential traces are forced by the full range in the constrained range argument
applied to the testing identity. -/
theorem TraceData.coeff_zero (d : TraceData E) (p : Four)
    (hp : ∀ v ∈ E, pairing p v = 0) (b : Fin d.n → ℝ) : d.coeff p b = 0 := by
  obtain ⟨u,_,hu⟩ := d.full 0 b
  rw [← hu,← d.green p u,hp _ (d.convection u),mul_zero]

private theorem wall_curve (dom : Domain Ω Γ) :
    ∃ γ : ℝ → Plane, Differentiable ℝ γ ∧ range γ = frontier Ω := by
  obtain ⟨d⟩ := dom.discMap
  obtain ⟨F,hF,_,hb,_⟩ :=
    DiscMap.regularBoundary dom (DiscMap.regularExtension dom (dom.disc_extension d))
  let e (t : ℝ) := Complex.exp (t * Complex.I)
  have he : Differentiable ℝ e := by unfold e; fun_prop
  refine ⟨(HalfPlane.plane ∘ F) ∘ e, (HalfPlane.plane.differentiable.comp
    (hF.differentiable (by simp))).comp he,?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact hb.mapsTo (mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t))
  · intro hx
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hx
    have h : e z.arg = z := by
      simpa only [mem_sphere_zero_iff_norm.mp hz,Complex.ofReal_one,one_mul] using
        Complex.norm_mul_exp_arg_mul_I z
    exact ⟨z.arg,congrArg (HalfPlane.plane ∘ F) h⟩

private theorem tangent_zero {x v : Plane} {ψ ρ : Plane → ℝ}
    (hn : gradient ρ x ≠ 0) (hv : fderiv ℝ ρ x v = 0)
    (hψ : fderiv ℝ ρ x (Extension.field ψ x) = 0) :
    fderiv ℝ ψ x v = 0 := by
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hv hψ ⊢
  simp only [smul_eq_mul, Extension.field] at hv hψ ⊢
  by_contra h
  apply hn
  ext i
  fin_cases i
  · simp only [Fin.zero_eta,gradient_zero,PiLp.zero_apply]
    apply mul_right_cancel₀ h
    linear_combination fderiv ℝ ψ x (1,0) * hv - v.2 * hψ
  · simp only [Fin.reduceFinMk,gradient_one,PiLp.zero_apply]
    apply mul_right_cancel₀ h
    linear_combination fderiv ℝ ψ x (0,1) * hv + v.1 * hψ

/-- A representative in the four-dimensional polynomial space is
constant on the entire boundary, including every inactive arc. -/
theorem TraceData.constant_on_wall (dom : Domain Ω Γ) (d : TraceData E) (p : Four)
    (hp : ∀ v ∈ E, pairing p v = 0) :
    ∃ C : ℝ, ∀ x ∈ frontier Ω, p.eval x = C := by
  obtain ⟨γ,hγ,hwall⟩ := wall_curve dom
  have hw (t : ℝ) : γ t ∈ frontier Ω := hwall ▸ mem_range_self t
  have hf : Differentiable ℝ p.eval := by
    unfold Four.eval Profile.sq
    fun_prop
  have hd (t : ℝ) : deriv (p.eval ∘ γ) t = 0 := by
    obtain ⟨ρ,b,hρ,hn,hz,hb⟩ := d.normals _ (hw t)
    have he : ρ ∘ γ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(hγ t).continuousAt.eventually hz.eventually_nhds] with r hr
      exact Chart.defining_zero hρ.continuous (hw r) hr
    have h := (hγ t).hasDerivAt
    have h₀ := ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
    have hv := (hb p).trans (d.coeff_zero p hp b)
    exact ((hf _).hasFDerivAt.comp_hasDerivAt t h).deriv.trans (tangent_zero hn h₀ hv)
  refine ⟨p.eval (γ 0),?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ : x ∈ range γ := hwall.symm ▸ hx
  exact is_const_of_deriv_eq_zero (hf.comp hγ) hd t 0

/-- The moment criterion for the curl range after polynomial propagation and the analytic
trace, localization and interaction inputs of Lemma 6.2. -/
theorem moment_form_of_traces (dom : Domain Ω Γ) (hpol : Propagates E)
    (d : TraceData E) : MomentForm E :=
  moment_form_of_wall dom E hpol (d.constant_on_wall dom)

end Planar.Interior
