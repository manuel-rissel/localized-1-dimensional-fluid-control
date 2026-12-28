module
public import SingleControl.Theorems.Navier
public import SingleControl.MirrorNormal

/-! # Curvature on the actual inlet and outlet -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Navier
open LocalizedBoundary.Spatial Planar.ArcControl Set Filter
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {s : ℝ}

theorem frame (n v : Vec) :
    ⟪v,n⟫_ℝ • n + ⟪v,turn n⟫_ℝ • turn n = ⟪n,n⟫_ℝ • v := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

def curvature (c : Arcs Ω Γ) (s : ℝ) : ℝ := ⟪deriv c.n s,turn (c.n s)⟫_ℝ

theorem unit_frame (hs : s ∈ region c) :
    HasDerivAt c.n (curvature c s • turn (c.n s)) s := by
  have hd := (c.regular.differentiable (by simp) s).hasDerivAt
  have he : (fun y => ⟪c.n y,c.n y⟫_ℝ) =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_Ioo.union isOpen_Ioo).mem_nhds hs] with y hy
    rw [real_inner_self_eq_norm_sq,Reflection.arc_unit (c := c) hy,one_pow]
  have hr := (hd.inner ℝ hd).deriv
  rw [he.deriv_eq,deriv_const,real_inner_comm (c.n s)] at hr
  have hz : ⟪deriv c.n s,c.n s⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
  have eq := frame (c.n s) (deriv c.n s)
  rw [hz, zero_smul,zero_add,real_inner_self_eq_norm_sq,Reflection.arc_unit hs,
    one_pow,one_smul] at eq
  rwa [curvature,eq]

theorem tangent (hs : s ∈ region c) :
    HasDerivAt c.ξ (vectorEquiv.symm (turn (c.n s))) s := by
  have h := c.oriented s ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hs)
  rw [← h, ← vectorEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (c.smooth.differentiable (by simp) s).hasDerivAt

/-- Apply the formula directly to either of the two arclength intervals. -/
theorem on_arcs {u : Plane → Plane} {Q : ℝ → ℝ} (hs : s ∈ region c)
    (hu : DifferentiableAt ℝ u (c.ξ s))
    (hQ : EqOn Q (fun y => ⟪vector (u (c.ξ y)),c.n y⟫_ℝ) (region c)) :
    2 * ⟪strain (fderiv ℝ u (c.ξ s)) (c.n s),turn (c.n s)⟫_ℝ =
      planarCurl u (c.ξ s) - 2 * curvature c s * ⟪vector (u (c.ξ s)),turn (c.n s)⟫_ℝ
        + 2 * deriv Q s :=
  navier_identity hu (tangent hs) (Reflection.arc_unit hs) (unit_frame hs)
    (hQ.eventuallyEq_of_mem ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hs))

end SingleControl.Theorems.Navier
