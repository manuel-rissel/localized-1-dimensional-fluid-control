module
public import SingleControl.ConeEffectiveEndpoints

/-! # Vorticity integration by parts against all energy tests -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {u : Plane → Vec}
open Planar.ArcControl
variable {c : Arcs Ω Γ} {r : Scalar Ω} {R : H Ω} {q : BoundaryData c}

/-- The scalar Green formula, with arclength data on the controlled
arcs and zero data on the remaining boundary. -/
def WallGreen (c : Arcs Ω Γ) (r : Scalar Ω) (R : H Ω) (q : BoundaryData c) : Prop :=
  ∀ (i : Fin 2) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, r x * fderiv ℝ ψ x (axis i) + R x i * ψ x) =
      ∫ y in Planar.ArcControl.region c, ψ (c.ξ y) * c.n y i * q y

private theorem interior_int (r : Scalar Ω) (R : H Ω) (i : Fin 2)
    {ψ : Plane → ℝ} (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    IntegrableOn (fun x => r x * fderiv ℝ ψ x (axis i) + R x i * ψ x) Ω := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x (axis i)) :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((Lp.memLp r).integrable_mul
    (hd.continuous.memLp_of_hasCompactSupport (p := 2) (hk.fderiv_apply ℝ _))).add
      (((Lp.memLp R).eval_piLp i).integrable_mul (hs.continuous.memLp_of_hasCompactSupport (p := 2) hk))

private theorem exterior_int (q : BoundaryData c) (i : Fin 2)
    {ψ : Plane → ℝ} (hs : ContDiff ℝ ∞ ψ) :
    IntegrableOn (fun y => ψ (c.ξ y) * c.n y i * q y) (Planar.ArcControl.region c) := by
  have hc : Continuous (fun y => ψ (c.ξ y) * c.n y i) :=
    (hs.continuous.comp c.smooth.continuous).mul
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp c.regular.continuous)
  obtain ⟨C,hC⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 c.L ∪ Icc c.d c.e))
  refine MemLp.integrable_mul (μ := Inlet.ds c)
    (MemLp.of_bound (p := 2) hc.aestronglyMeasurable C ?_) (Lp.memLp q)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy
  exact hC _ (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy)

private theorem compact_green (h : Domain Ω Γ) (hg : WallGreen c r R q)
    (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)
    {z : X Ω} (he : ⇑(val Ω z) =ᵐ[volume.restrict Ω] u) :
    ⟪val Ω z, turnField Ω R⟫_ℝ + ⟪curl Ω z,r⟫_ℝ =
      ⟪q,traceMap h c (tangent Ω z)⟫_ℝ := by
  let π (i : Fin 2) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hs (i : Fin 2) := (π i).contDiff.comp hu
  have hc (i : Fin 2) := hk.comp_left (map_zero (π i))
  have hd (i : Fin 2) (x : Plane) :
      fderiv ℝ (π i ∘ u) x = (π i).comp (fderiv ℝ u x) :=
    ((π i).hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  have hi := congrArg₂ (· - ·) (hg 0 _ (hs 1) (hc 1)) (hg 1 _ (hs 0) (hc 0))
  rw [← integral_sub (interior_int r R 0 (hs 1) (hc 1)) (interior_int r R 1 (hs 0) (hc 0)),
    ← integral_sub (exterior_int q 0 (hs 1)) (exterior_int q 1 (hs 0))] at hi
  refine Eq.trans ?_ (hi.trans ?_)
  · rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [he,turnField_ae R,(curl_agrees z (curl Ω z)).mpr rfl,
      derivative_ae (j := tangent Ω z) h hu he 0,
      derivative_ae (j := tangent Ω z) h hu he 1] with x hx ht hz h₀ h₁
    change z.val 1 x = _ at h₀
    change z.val 2 x = _ at h₁
    rw [hx,ht,hz,h₀,h₁,hd,hd]
    simp [π,PiLp.inner_apply,Fin.sum_univ_two]
    ring
  · rw [← insertion_eq,smooth_pairing h q hu he]
    apply integral_congr_ae
    filter_upwards with y
    simp [π,tau,PiLp.inner_apply,Fin.sum_univ_two]
    ring

/-- The full viscous boundary pairing follows from the scalar Green
identity. In particular the signs are fixed by the choice of rotation. -/
theorem WallGreen.pair (hg : WallGreen c r R q) (h : Domain Ω Γ) (z : X Ω) :
    ⟪val Ω z, turnField Ω R⟫_ℝ + ⟪curl Ω z,r⟫_ℝ =
      ⟪q,traceMap h c (tangent Ω z)⟫_ℝ := by
  refine stream_induction h (isClosed_eq
    (((val Ω).continuous.inner continuous_const).add
      ((curl Ω).continuous.inner continuous_const))
      (continuous_const.inner ((traceMap h c).continuous.comp (tangent Ω).continuous))) ?_ z
  intro w ψ hψ _ hw
  obtain ⟨a,ha,hk,_,he,_⟩ := smooth_restriction h.bounded.isCompact_closure
    isOpen_univ (subset_univ _) (f := fun _ => 1) contDiffOn_const
  refine compact_green h hg (ha.smul (turn.contDiff.comp (smooth_gradient hψ))) hk.smul_right ?_
  filter_upwards [hw,ae_restrict_mem h.isOpen.measurableSet] with x hx hi
  change _ = a x • (turn ∘ gradient ψ) x
  rw [he (subset_closure hi),one_smul,hx]
end SingleControl.Cone.Rough
