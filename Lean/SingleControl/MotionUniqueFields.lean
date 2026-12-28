module
public import SingleControl.MotionUniqueGradient

/-!
# Difference fields for physical wall motions
-/

@[expose] public noncomputable section

namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m n : Motion p φ ν T F α)

/-- Both physical weak partial derivatives, as one vector. -/
def vortGradient (t : ℝ) : H Ω := Kinetic.vectorField (fun i => m.Dvort i t)

theorem vortGradient_ae (t : ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i, m.vortGradient t x i = m.Dvort i t x :=
  Kinetic.vectorField_ae _

theorem vortGradient_memLp {a : ℝ} (ha : 0 < a) :
    MemLp m.vortGradient 2 (volume.restrict (Icc a T)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact Kinetic.vectorField_memLp (m.curl_energy a ha)

theorem tangent {t : ℝ} (ht : t ∈ Icc 0 T) : m.U t - n.U t ∈ Solenoidal Ω := by
  intro q hq hk
  rw [inner_sub_right,gradTest,inner_ofTest,inner_ofTest,
    m.normal t ht q hq hk,n.normal t ht q hq hk,sub_self]

theorem difference_jet {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ v : X Ω, val Ω v = m.U t - n.U t ∧ Spatial.curl Ω v = m.vort t - n.vort t := by
  have h0 : ((m.u t).val - (n.u t).val) 0 = m.U t - n.U t := by
    rw [PiLp.sub_apply,m.value t ht,n.value t ht]
  have hv : (m.u t).val - (n.u t).val ∈ X Ω :=
    ⟨(H1 Ω).sub_mem (m.u t).property (n.u t).property,
      show ((m.u t).val - (n.u t).val) 0 ∈ Solenoidal Ω from
        h0.symm ▸ m.tangent n (Ioc_subset_Icc_self ht)⟩
  refine ⟨⟨_,hv⟩,h0,?_⟩
  change curlJet Ω ((m.u t).val - (n.u t).val) = _
  rw [map_sub,(isCurl_iff _ _).mp (m.curl t ht),(isCurl_iff _ _).mp (n.curl t ht)]

private def row (w d : Scalar Ω) (i : Fin 2) (q : Plane → ℝ) (x : Plane) : ℝ :=
  w x * fderiv ℝ q x (axis i) + d x * q x

private theorem row_integrable (w d : Scalar Ω) (i : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    IntegrableOn (row w d i q) Ω := by
  have hf : MemLp (fun x => fderiv ℝ q x (axis i)) 2 (volume.restrict Ω) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  exact ((Lp.memLp w).integrable_mul hf).add
    ((Lp.memLp d).integrable_mul (hq.continuous.memLp_of_hasCompactSupport (p := 2) hk))

private theorem parts_of_row {G : H Ω} {w : Scalar Ω} (i : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q)
    (h : (∫ x in Ω, w x * fderiv ℝ q x (axis i) + G x i * q x) = 0) :
    Kinetic.Parts w G i q := by
  have hf : MemLp (fun x => fderiv ℝ q x (axis i)) 2 (volume.restrict Ω) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  have hi := (Lp.memLp w).integrable_mul hf
  have hj := ((Lp.memLp G).eval_piLp i).integrable_mul (hq.continuous.memLp_of_hasCompactSupport (p := 2) hk)
  exact add_eq_zero_iff_eq_neg.mp ((integral_add hi hj).symm.trans h)

theorem vort_interior (dom : Domain Ω Γ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), Kinetic.Interior (m.vort t) (m.vortGradient t) := by
  filter_upwards [m.vorticity] with t ht
  intro i q hq hk hs
  apply parts_of_row i hq hk
  refine Eq.trans (integral_congr_ae ?_) ((ht i q hq hk).trans ?_)
  · filter_upwards [m.vortGradient_ae t] with x hx using by rw [hx]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hw := c.frontier_mem dom ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hy)
    have hz : c.ξ y ∉ tsupport q := fun he => hw.2 (dom.isOpen.interior_eq.symm ▸ hs he)
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]

theorem vort_difference :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Kinetic.Ambient (m.vort t - n.vort t) (m.vortGradient t - n.vortGradient t) := by
  filter_upwards [m.vorticity,n.vorticity] with t hm hn
  intro i q hq hk
  apply parts_of_row i hq hk
  have hp : (∫ x in Ω, row (m.vort t) (m.Dvort i t) i q x - row (n.vort t) (n.Dvort i t) i q x) = 0 := by
    rw [integral_sub (row_integrable _ _ i hq hk) (row_integrable _ _ i hq hk)]
    exact sub_eq_zero.mpr ((hm i q hq hk).trans (hn i q hq hk).symm)
  refine Eq.trans (integral_congr_ae ?_) hp
  filter_upwards [Lp.coeFn_sub (m.vort t) (n.vort t),Lp.coeFn_sub (m.vortGradient t) (n.vortGradient t),
    m.vortGradient_ae t,n.vortGradient_ae t] with x hx hy h₁ h₂
  simp only [hx,hy,Pi.sub_apply,PiLp.sub_apply,h₁,h₂,row,sub_mul]
  abel

theorem diffusion_power (dom : Domain Ω Γ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⟪turnField Ω (m.U t - n.U t),m.vortGradient t - n.vortGradient t⟫_ℝ =
        ‖m.vort t - n.vort t‖^2 := by
  filter_upwards [m.vort_difference n,ae_restrict_mem measurableSet_Ioo] with t hp ht
  obtain ⟨v,hv,hc⟩ := m.difference_jet n (Ioo_subset_Ioc_self ht)
  rw [← hv]
  exact hp.power dom v hc

end SingleControl.Wall.Motion
