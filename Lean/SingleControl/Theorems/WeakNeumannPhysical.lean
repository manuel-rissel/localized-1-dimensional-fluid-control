module
public import SingleControl.Theorems.WeakNeumannComponents

/-! # The actual L² normal trace of an H¹ field

The normal component is the scalar trace of each Cartesian component
contracted against the outward unit normal. The angular coordinate has
arclength element equal to speed times angular measure.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace Planar.Interior
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {G : WallGeometry Ω}
  {B : H¹(region Ω) →L[ℝ] WallL2} {q : WallL2} {u : H1 Ω} {v : Fin 2 → H¹(region Ω)}

/-- Contract the two scalar traces with the clockwise rotation of
the unit tangent. -/
def Outward (G : WallGeometry Ω) (B : H¹(region Ω) →L[ℝ] WallL2)
    (v : Fin 2 → H¹(region Ω)) (q : WallL2) : Prop :=
  ∀ᵐ t ∂angularMeasure, G.speed t * q t =
    weight G 0 t * B (v 0) t + weight G 1 t * B (v 1) t

theorem outward_exists (G : WallGeometry Ω) (B : H¹(region Ω) →L[ℝ] WallL2)
    (v : Fin 2 → H¹(region Ω)) : ∃ q, Outward G B v q := by
  have hc (i : Fin 2) : Continuous (fun t => weight G i t / G.speed t) :=
    (weight_continuous G i).div G.speed_continuous fun t => (G.speed_pos t).ne'
  have h := (weighted_mem (hc 0) (B (v 0))).add (weighted_mem (hc 1) (B (v 1)))
  refine ⟨h.toLp _,?_⟩
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht,Pi.add_apply,mul_add,← mul_assoc,← mul_assoc,
    mul_div_cancel₀ _ (G.speed_pos t).ne',mul_div_cancel₀ _ (G.speed_pos t).ne']

def div (dom : Domain Ω Γ) (v : Fin 2 → H¹(region Ω)) : Scalar Ω :=
  diff dom 0 (v 0) + diff dom 1 (v 1)

theorem Outward.parts (hq : Outward G B v q) (hG : WallFlux Ω G.γ)
    (hB : IsTrace dom G B) (hv : Components dom u v) (z : H¹(region Ω)) :
    ⟪base dom z,div dom v⟫_ℝ + normal dom (u.val 0) z =
      ∫ t, G.speed t * q t * B z t ∂angularMeasure := by
  have hi (i : Fin 2) : Integrable (fun t => weight G i t * B (v i) t * B z t) angularMeasure :=
    (weighted_mem (weight_continuous G i) (B (v i))).integrable_mul (Lp.memLp (B z))
  rw [div,inner_add_right,hv.normal_sum,add_add_add_comm,
    hB.green hG 0 (v 0) z,hB.green hG 1 (v 1) z,← integral_add (hi 0) (hi 1)]
  apply integral_congr_ae
  filter_upwards [hq] with t ht
  rw [ht,add_mul]

theorem Outward.sol (hq : Outward G B v q) (hG : WallFlux Ω G.γ)
    (hB : IsTrace dom G B) (hv : Components dom u v) (hu : DriftCompare.Sol (u.val 0)) :
    div dom v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine (testSpace_dense dom.isOpen).induction_on
    (p := fun a => ⟪a,div dom v⟫_ℝ = 0) (div dom v)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro a
  obtain ⟨hφ,hk,hs,he⟩ := representative_represents a
  obtain ⟨z,hz⟩ := restricts_test dom hφ hk
  have hb : base dom z = a.val := Lp.ext (hz.value.trans he)
  have hw : B z = 0 := by
    apply Lp.ext
    refine (hB hz).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    filter_upwards with t
    change representative Ω a (G.γ t.val) = 0
    exact image_eq_zero_of_notMem_tsupport fun h =>
      (G.onWall t.val).2 (dom.isOpen.interior_eq.symm ▸ hs h)
  have hn : normal dom (u.val 0) z = 0 := by
    change ⟪u.val 0,grad dom z⟫_ℝ = _
    rw [hz.grad_test hk,real_inner_comm]
    exact hu _ hφ hk hs
  have hp := hq.parts hG hB hv z
  rw [hb,hn,add_zero,hw] at hp
  refine hp.trans (integral_eq_zero_of_ae ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2 angularMeasure] with t ht
  rw [ht,Pi.zero_apply,mul_zero]

/-- All scalar H¹ tests, including constants, see the same arclength
density as the Cartesian traces of the vector components. -/
theorem Outward.green (hq : Outward G B v q) (hG : WallFlux Ω G.γ)
    (hB : IsTrace dom G B) (hv : Components dom u v) (hu : DriftCompare.Sol (u.val 0))
    (z : H¹(region Ω)) :
    normal dom (u.val 0) z = ∫ t, G.speed t * q t * B z t ∂angularMeasure := by
  rw [← hq.parts hG hB hv z,hq.sol hG hB hv hu,inner_zero_right,zero_add]

theorem Outward.total (hq : Outward G B v q) (hG : WallFlux Ω G.γ)
    (hB : IsTrace dom G B) (hv : Components dom u v) (hu : DriftCompare.Sol (u.val 0)) :
    (∫ t, G.speed t * q t ∂angularMeasure) = 0 := by
  obtain ⟨φ,hφ,hk,he⟩ := Pole.cutoff dom
  obtain ⟨z,hz⟩ := restricts_test dom hφ hk
  have hg : grad dom z = 0 := by
    rw [hz.grad_test hk]
    apply Lp.ext
    filter_upwards [gradTest_ae Ω φ hφ hk,ae_restrict_mem dom.isOpen.measurableSet,
      Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx hi h₀
    have h : φ =ᶠ[𝓝 x] fun _ => 1 := he x (subset_closure hi)
    rw [hx,h₀,Pi.zero_apply]
    simp [Spatial.gradient,h.fderiv_eq (𝕜 := ℝ)]
  refine Eq.trans (integral_congr_ae ?_) ((hq.green hG hB hv hu z).symm.trans ?_)
  · filter_upwards [hB hz] with t ht
    have ho : φ (point G t) = 1 := (he _ (G.onWall t.val).1).self_of_nhds
    rw [ht,Function.comp_apply,ho,mul_one]
  change ⟪u.val 0,grad dom z⟫_ℝ = _
  rw [hg,inner_zero_right]

end SingleControl.Theorems.WeakNeumann
