module
public import Boundary.ForcedEvolution
public import Boundary.WeakResidual
public import Boundary.Stream
public import Boundary.MomentumJet

/-!
# The spatial momentum identity for interior tests

The Dirichlet form in vorticity coordinates equals the gradient pairing
against any compactly supported solenoidal test. In two dimensions the
difference is a pair of mixed derivatives of the test, which cancel by
symmetry. Integration by parts uses only the weak derivatives of the
velocity. No boundary trace of its vorticity is required.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Spatial
open Set MeasureTheory Filter
open scoped InnerProductSpace ContDiff

variable {Ω : Set Plane} {φ : Plane → Vec} {K : ℝ}

/-- Integrating the two rotated derivatives of the test by parts gives
the same mixed derivative in both orders. -/
private theorem mixed (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (u v : X Ω) (hv : ∀ i : Fin 2, ⇑(v.val i.succ) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ φ x (axis i)) :
    ⟪turnField Ω (v.val 2),u.val 1⟫_ℝ = ⟪turnField Ω (v.val 1),u.val 2⟫_ℝ := by
  let D (i : Fin 2) (x : Plane) := fderiv ℝ φ x (axis i)
  have hD (i : Fin 2) : ContDiff ℝ ∞ (D i) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hid (i j : Fin 2) : ⟪turnField Ω (v.val i.succ),u.val j.succ⟫_ℝ =
      -(∫ x in Ω, ⟪turn (fderiv ℝ (fderiv ℝ φ) x (axis j) (axis i)),u.val 0 x⟫_ℝ) := by
    have h := (mem_H1_iff Ω u.val).mp u.property.1 (turn ∘ D i)
      (turn.contDiff.comp (hD i)) ((hk.fderiv_apply ℝ (axis i)).comp_left (map_zero turn))
      ((tsupport_comp_subset (map_zero turn) _).trans
        ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hs)) j
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
    · filter_upwards [turnField_ae (v.val i.succ),hv i] with x hx hy
      rw [hx,hy]
      rfl
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    have ha := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_comp x turn.differentiableAt ((hD i).differentiable (by simp) x),
      turn.fderiv,ContinuousLinearMap.comp_apply]
    unfold D
    rw [fderiv_clm_apply ha (differentiableAt_const _)]
    simp
  have he (x : Plane) := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp) (axis 0) (axis 1)
  exact (hid 1 0).trans (by simp only [he]; exact (hid 0 1).symm)

private lemma trace_free (a b c d : Vec) (h : a 0 + b 1 = 0) :
    (⟪a,c⟫_ℝ + ⟪b,d⟫_ℝ) + ⟪turn a,d⟫_ℝ =
      ⟪(a 1-b 0),(c 1-d 0)⟫_ℝ + ⟪turn b,c⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,eq_neg_of_add_eq_zero_left h]
  ring

/-- For compactly supported divergence-free tests the viscosity term
is exactly the L² pairing of the two curls. -/
theorem curl_test_inner (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0)
    (u v : X Ω) (hv : ∀ i : Fin 2, ⇑(v.val i.succ) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ φ x (axis i)) :
    (∑ i : Fin 2, ⟪v.val i.succ,u.val i.succ⟫_ℝ) = ⟪curl Ω v,curl Ω u⟫_ℝ := by
  rw [Fin.sum_univ_two,show (0 : Fin 2).succ = 1 from rfl,show (1 : Fin 2).succ = 2 from rfl]
  apply add_right_cancel (b := ⟪turnField Ω (v.val 1),u.val 2⟫_ℝ)
  conv_rhs => rw [← mixed hφ hk hs u v hv]
  simp only [L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℝ) (v.val 1) (u.val 1)
  have hj := L2.integrable_inner (𝕜 := ℝ) (v.val 2) (u.val 2)
  rw [← integral_add hi hj,← integral_add (hi.fun_add hj) (L2.integrable_inner (𝕜 := ℝ) _ _),
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [turnField_ae (v.val 1),turnField_ae (v.val 2),
    (curl_agrees u (curl Ω u)).mpr rfl,(curl_agrees v (curl Ω v)).mpr rfl,hv 0,hv 1] with x h₁ h₂ hu hx hv₀ hv₁
  rw [h₁,h₂,hu,hx]
  apply trace_free
  have h := hd x
  rw [divergence,Fin.sum_univ_two,← hv₀,← hv₁] at h
  exact h

/-- After spatial integration the residual is the negative of the
time-tested variational equation. -/
theorem residual_eq_jet (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0) (l : VelocityInterpolation Ω K)
    (v : X Ω) (hv : ⇑(val Ω v) =ᵐ[volume.restrict Ω] φ)
    (hD : ∀ i : Fin 2, ⇑(v.val i.succ) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ φ x (axis i))
    (u : X Ω) (F : H Ω) (ν : ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    IntegrableOn (residual ν (val Ω u) ⟨u.val,u.property.1⟩ F φ χ t) Ω ∧
    (∫ x in Ω, residual ν (val Ω u) ⟨u.val,u.property.1⟩ F φ χ t x) =
      -(deriv χ t * ⟪val Ω v,val Ω u⟫_ℝ + χ t * (⟪val Ω v,F⟫_ℝ -
        ν * ⟪curl Ω v,curl Ω u⟫_ℝ - convectionForm l u u v)) := by
  let A (i : Fin 2) (x : Plane) :=
    ν * ⟪v.val i.succ x,u.val i.succ x⟫_ℝ - ⟪v.val i.succ x,l.row i u u x⟫_ℝ
  have hν (i : Fin 2) :=
    (L2.integrable_inner (𝕜 := ℝ) (v.val i.succ) (u.val i.succ)).const_mul ν
  have hr (i : Fin 2) := L2.integrable_inner (𝕜 := ℝ) (v.val i.succ) (l.row i u u)
  have hi (i : Fin 2) : Integrable (A i) (volume.restrict Ω) := (hν i).sub (hr i)
  have ha (i : Fin 2) : (∫ x in Ω, A i x) =
      ν * ⟪v.val i.succ,u.val i.succ⟫_ℝ - ⟪v.val i.succ,l.row i u u⟫_ℝ := by
    unfold A
    rw [integral_sub (hν i) (hr i),integral_const_mul,L2.inner_def,L2.inner_def]
  let R (x : Plane) := -deriv χ t * ⟪val Ω v x,val Ω u x⟫_ℝ +
    χ t * ((∑ i, A i x) - ⟪val Ω v x,F x⟫_ℝ)
  have he : residual ν (val Ω u) ⟨u.val,u.property.1⟩ F φ χ t =ᵐ[volume.restrict Ω] R := by
    filter_upwards [hv, eventually_all.mpr hD, eventually_all.mpr (fun i => l.row_ae i u u)]
      with x hx hy hz
    unfold residual R
    dsimp only
    rw [hx,real_inner_comm (val Ω u x),real_inner_comm (F x)]
    have h (i : Fin 2) : A i x = ν * ⟪u.val i.succ x,fderiv ℝ φ x (axis i)⟫_ℝ -
        val Ω u x i * ⟪val Ω u x,fderiv ℝ φ x (axis i)⟫_ℝ := by
      unfold A
      rw [hy i,hz i,real_inner_smul_right,real_inner_comm _ (u.val i.succ x),
        real_inner_comm _ (val Ω u x)]
    simp only [h]
  have hm := (L2.integrable_inner (𝕜 := ℝ) (val Ω v) (val Ω u)).const_mul (-deriv χ t)
  have hF := L2.integrable_inner (𝕜 := ℝ) (val Ω v) F
  have hsum : Integrable (fun x => ∑ i, A i x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hq : Integrable (fun x => χ t * ((∑ i, A i x) - ⟪val Ω v x,F x⟫_ℝ)) (volume.restrict Ω) :=
    (hsum.sub hF).const_mul (χ t)
  refine ⟨(hm.fun_add hq).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  unfold R
  rw [integral_add hm hq,integral_const_mul,integral_const_mul,integral_sub hsum hF,
    integral_finsetSum _ (fun i _ => hi i),← L2.inner_def,← L2.inner_def]
  simp only [ha,Finset.sum_sub_distrib,← Finset.mul_sum,curl_test_inner hφ hk hs hd u v hD,
    convectionForm]
  ring

/-- A single velocity jet represents the given spatial test for every
velocity, force, viscosity and time test. -/
theorem momentum_spatial (ho : IsOpen Ω) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0)
    (l : VelocityInterpolation Ω K) :
    ∃ v : X Ω, ∀ (u : X Ω) (F : H Ω) (ν : ℝ) (χ : ℝ → ℝ) (t : ℝ),
      IntegrableOn (residual ν (val Ω u) ⟨u.val,u.property.1⟩ F φ χ t) Ω ∧
      (∫ x in Ω, residual ν (val Ω u) ⟨u.val,u.property.1⟩ F φ χ t x) =
        -(deriv χ t * ⟪val Ω v,val Ω u⟫_ℝ + χ t * (⟪val Ω v,F⟫_ℝ -
          ν * ⟪curl Ω v,curl Ω u⟫_ℝ - convectionForm l u u v)) := by
  obtain ⟨v,hv,hD⟩ := test_jet ho hφ hk hs hd
  exact ⟨v,residual_eq_jet hφ hk hs hd l v hv hD⟩

end LocalizedBoundary.Spatial
