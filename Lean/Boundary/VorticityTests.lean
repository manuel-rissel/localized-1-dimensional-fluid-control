module
public import Boundary.FastFlux
public import Boundary.TimeIncrement
public import Boundary.CurlViscous
public import Boundary.BackgroundPair

/-!
# Interior vorticity increments from the momentum equation

Testing by a rotated gradient keeps the prescribed force in the original
energy space. The spatial identities are needed almost everywhere, while
the resulting vorticity increment holds at every time.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {ν a b : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}

omit spatialPair in
private theorem turn_force (v : H Ω) (q : TestSpace Ω) :
    forcePair v (turn ∘ gradient (representative Ω q)) = -⟪testGrad Ω q,turnField Ω v⟫_ℝ := by
  rw [forcePair,L2.inner_def,←integral_neg]
  have hr := representative_represents q
  have hg : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient (representative Ω q) :=
    gradTest_ae Ω _ hr.1 hr.2.1
  apply integral_congr_ae
  filter_upwards [hg,turnField_ae v] with y hy hv
  rw [hy,hv,Function.comp_apply,inner_turn,real_inner_comm]

theorem ScalarSegment.curl_increment (s : ScalarSegment l ν a b F x α β)
    (hab : a < b) {Z : ℝ → Scalar Ω} {A M : ℝ → H Ω} {f : ℝ → Plane → ℝ}
    (hZ : ContinuousOn Z (Icc a b))
    (hz : ∀ t, IsCurl (l.motion α β s.z t) (Z t))
    (hg : ∀ᵐ t ∂volume.restrict (Icc a b), LiftGraph (Z t) (A t) (f t))
    (hm : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ q : TestSpace Ω,
      stressPair ((l.motion α β s.z t).val 0) ((l.motion α β s.z t).val 0)
        (turn ∘ gradient (representative Ω q)) = -⟪testGrad Ω q,M t⟫_ℝ)
    (hi : MemLp (fun t => M t - ν • A t + turnField Ω (F t)) 2 (volume.restrict (Icc a b))) :
    IntervalFlux a b Z (fun t => M t - ν • A t + turnField Ω (F t)) := by
  let B (t : ℝ) := M t - ν • A t + turnField Ω (F t)
  intro q t ht
  obtain ⟨hp,k,hs,_⟩ := representative_represents q
  let φ := turn ∘ gradient (representative Ω q)
  have hφ : ContDiff ℝ ∞ φ := turn.contDiff.comp (smooth_gradient hp)
  have hk : HasCompactSupport φ := (compact_gradient k).comp_left (map_zero turn)
  have hs' : tsupport φ ⊆ Ω := by
    apply (tsupport_comp_subset (map_zero turn) _).trans
    change tsupport (gradMap ∘ fderiv ℝ (representative Ω q)) ⊆ Ω
    exact (tsupport_comp_subset (map_zero gradMap) _).trans ((tsupport_fderiv_subset ℝ).trans hs)
  have hd := divergence_turn_gradient hp
  let g (s : ℝ) := ⟪testGrad Ω q,B s⟫_ℝ
  have hi' : IntegrableOn B (Icc a b) := hi.integrable (by norm_num)
  have he (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
      (hts : tsupport χ ⊆ Ioo a b) :
      (∫ t in Ioo a b, deriv χ t * ⟪q.val,Z t⟫_ℝ + χ t * g t) = 0 := by
    refine Eq.trans ?_ (s.momentum φ hφ hk hs' hd χ hχ hc hts)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hg,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hm] with r hr hM
    rw [residual_pair ν _ _ hφ hk χ, hM q,turn_force (F r) q]
    change _ = -deriv χ r * forcePair _ (fun y => turn (gradient (representative Ω q) y)) +
      χ r * (ν * viscousPair _ (fun y => turn (gradient (representative Ω q) y)) - _ - _)
    rw [curl_force _ (hz r) q,curl_viscous _ (hz r) hr q]
    dsimp only [g,B]
    rw [inner_add_right,inner_sub_right,real_inner_smul_right]
    ring
  have hj : IntervalIntegrable B volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi'.mono_set (Icc_subset_Icc_right ht.2))
  rw [inner_sub_right]
  refine (time_increment hab (continuousOn_const.inner hZ)
    (hi'.const_inner (testGrad Ω q)) he t ht).trans ?_
  exact (innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hj

end LocalizedBoundary
