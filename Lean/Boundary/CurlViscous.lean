module

public import Boundary.Background
public import Boundary.WallPath

/-!
# Curl and diffusion on rotated scalar tests

A quarter-turn of a test gradient pairs with minus the vorticity.
For the viscous term the derivative commutes with the rotated gradient.
Two integrations by parts then give the corresponding gradient pairing.
The test support stays in the interior, so the scalar trace may be nonzero.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω : Set Plane} {ω : Scalar Ω} {G : H Ω} {p f : Plane → ℝ}

private def partialTest (i : Fin 2) (p : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ p x (axis i)

private theorem partial_smooth (hp : ContDiff ℝ (⊤ : ℕ∞) p) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialTest i p) :=
  (hp.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_mem (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p)
    (i : Fin 2) : MemLp (partialTest i p) 2 (volume.restrict Ω) :=
  (partial_smooth hp i).continuous.memLp_of_hasCompactSupport (k.fderiv_apply ℝ _)

private theorem partial_unit (hp : ContDiff ℝ (⊤ : ℕ∞) p) (i j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y => p y • unit j) x (axis i) = partialTest i p x • unit j :=
  congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
    ((hp.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv

private theorem integrable_component (v : H Ω) (i : Fin 2)
    (hp : MemLp p 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => v x i * p x) Ω :=
  ((Lp.memLp v).eval_piLp i).integrable_mul hp

private theorem curl_integral (u : H1 Ω) (hw : IsCurl u ω)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p) (hs : tsupport p ⊆ Ω) :
    forcePair (u.val 0) (turn ∘ gradient p) = -(∫ x in Ω, ω x * p x) := by
  have hm : MemLp p 2 (volume.restrict Ω) := hp.continuous.memLp_of_hasCompactSupport k
  have hj (i j : Fin 2) :
      (∫ x in Ω, u.val i.succ x j * p x) =
        -(∫ x in Ω, u.val 0 x j * partialTest i p x) := by
    have h := (mem_H1_iff Ω u.val).mp u.property (fun y => p y • unit j)
      (hp.smul contDiff_const) (k.smul_right (f' := fun _ => unit j))
      ((tsupport_smul_subset_left p (fun _ => unit j)).trans hs) i
    simp only [partial_unit hp] at h
    simpa [unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm] using h
  have he : (∫ x in Ω, ω x * p x) =
      (∫ x in Ω, u.val 1 x 1 * p x) - (∫ x in Ω, u.val 2 x 0 * p x) := by
    rw [← integral_sub (integrable_component (u.val 1) 1 hm)
      (integrable_component (u.val 2) 0 hm)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx,sub_mul]
  rw [he,show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,hj,hj,neg_sub_neg,neg_sub,
    ← integral_sub (integrable_component (u.val 0) 1 (partial_mem hp k 0))
      (integrable_component (u.val 0) 0 (partial_mem hp k 1))]
  apply integral_congr_ae
  filter_upwards with x
  simp [PiLp.inner_apply,Fin.sum_univ_two,partialTest,axis]
  ring

theorem curl_force (u : H1 Ω) {ω : Scalar Ω} (hw : IsCurl u ω) (q : TestSpace Ω) :
    forcePair (u.val 0) (fun x => turn (gradient (representative Ω q) x)) =
      -⟪q.val,ω⟫_ℝ := by
  obtain ⟨hp,k,hs,he⟩ := representative_represents q
  refine (curl_integral u hw hp k hs).trans ?_
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,Real.inner_apply,mul_comm]

private theorem partial_turn (hp : ContDiff ℝ (⊤ : ℕ∞) p) (i : Fin 2) (x : Plane) :
    fderiv ℝ (turn ∘ gradient p) x (axis i) = turn (gradient (partialTest i p) x) := by
  have hs := (hp.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h := (hp.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hd : fderiv ℝ (gradient p) x = gradMap.comp (fderiv ℝ (fderiv ℝ p) x) :=
    (gradMap.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  have he : fderiv ℝ (partialTest i p) x = fderiv ℝ (fderiv ℝ p) x (axis i) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [show fderiv ℝ (partialTest i p) x = _ from
      (h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) x)).fderiv]
    simpa using hs v (axis i)
  rw [fderiv_comp x turn.differentiableAt ((smooth_gradient hp).differentiable (by simp) x),
    turn.fderiv,hd]
  change turn (gradMap _) = turn (gradMap (fderiv ℝ (partialTest i p) x))
  rw [he]
  rfl

private theorem lift_parts (hg : LiftGraph ω G f)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p) (hs : tsupport p ⊆ Ω)
    (i : Fin 2) :
    (∫ x in Ω, ω x * partialTest i p x) = -(∫ x in Ω, G x i * p x) := by
  obtain ⟨hf,z,V,hz,hw,hG⟩ := hg
  have h₁ : (∫ x in Ω, z x * partialTest i p x) = -(∫ x in Ω, V x i * p x) := by
    have h := hz.zeroTrace (fun x => p x • unit i) (hp.smul contDiff_const)
      (k.smul_right (f' := fun _ => unit i))
    have hd (x : Plane) :
        divergence (fun y => p y • unit i) x = partialTest i p x := by
      simp only [divergence,partial_unit hp]
      simp [unit]
    simp only [hd] at h
    rw [← add_eq_zero_iff_eq_neg,add_comm,add_eq_zero_iff_eq_neg]
    simpa [unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm] using h
  have h₂ : (∫ x in Ω, f x * partialTest i p x) = -(∫ x in Ω, partialTest i f x * p x) := by
    have h := test_parts (φ := fun x => p x • unit i) (hp.smul contDiff_const)
      (k.smul_right (f' := fun _ => unit i))
      ((tsupport_smul_subset_left p (fun _ => unit i)).trans hs)
      i (ψ := fun x => f x • unit i) (hf.smul contDiff_const)
    simp only [partial_unit hp,partial_unit hf] at h
    simpa [unit,real_inner_smul_left,real_inner_smul_right,EuclideanSpace.inner_single_left,
      mul_comm] using h
  have hm : MemLp p 2 (volume.restrict Ω) := hp.continuous.memLp_of_hasCompactSupport k
  have hi : IntegrableOn (fun x => z x * partialTest i p x) Ω :=
    (Lp.memLp z).integrable_mul (partial_mem hp k i)
  have hj : IntegrableOn (fun x => f x * partialTest i p x) Ω :=
    ((hf.continuous.mul (partial_smooth hp i).continuous).integrable_of_hasCompactSupport
      ((k.fderiv_apply ℝ (axis i)).mul_left (f := f))).integrableOn
  have hk : IntegrableOn (fun x => partialTest i f x * p x) Ω :=
    (((partial_smooth hf i).continuous.mul hp.continuous).integrable_of_hasCompactSupport
      (k.mul_left (f := partialTest i f))).integrableOn
  calc
    _ = ∫ x in Ω, z x * partialTest i p x + f x * partialTest i p x := by
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rw [hx,add_mul]
    _ = -(∫ x in Ω, V x i * p x + partialTest i f x * p x) := by
      rw [integral_add hi hj,integral_add (integrable_component V i hm) hk,h₁,h₂,neg_add]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      rw [hx,PiLp.add_apply,add_mul]
      fin_cases i <;> simp [partialTest,axis]

private theorem curl_derivative (u : H1 Ω) (hw : IsCurl u ω)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p) (hs : tsupport p ⊆ Ω)
    (i : Fin 2) :
    (∫ x in Ω, ⟪u.val i.succ x,turn (gradient p x)⟫_ℝ) =
      ∫ x in Ω, ω x * partialTest i p x := by
  have hs' : tsupport (turn ∘ gradient p) ⊆ Ω :=
    (tsupport_comp_subset (map_zero turn) (gradient p)).trans
      ((tsupport_comp_subset (map_zero gradMap) (fderiv ℝ p)).trans
        ((tsupport_fderiv_subset ℝ).trans hs))
  have h := (mem_H1_iff Ω u.val).mp u.property (turn ∘ gradient p)
    (turn.contDiff.comp (smooth_gradient hp)) ((compact_gradient k).comp_left (map_zero turn))
    hs' i
  simp only [partial_turn hp i, Function.comp_apply] at h
  refine (Eq.trans ?_ h).trans ?_
  · apply integral_congr_ae
    filter_upwards with x using real_inner_comm _ _
  have hc := curl_integral u hw (partial_smooth hp i) (k.fderiv_apply ℝ (axis i))
    ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hs)
  refine Eq.trans (congrArg Neg.neg ?_) ((congrArg Neg.neg hc).trans (neg_neg _))
  apply integral_congr_ae
  filter_upwards with x using real_inner_comm _ _

/-- The viscous pairing reduces to the weak gradient of the vorticity. -/
theorem curl_viscous (u : H1 Ω) {ω : Scalar Ω} (hw : IsCurl u ω)
    {G : H Ω} {f : Plane → ℝ} (hg : LiftGraph ω G f) (q : TestSpace Ω) :
    viscousPair u.val (fun x => turn (gradient (representative Ω q) x)) =
      -⟪testGrad Ω q,G⟫_ℝ := by
  obtain ⟨hp,k,hs,_⟩ := representative_represents q
  let p := representative Ω q
  have h (i : Fin 2) : (∫ x in Ω,
      ⟪u.val i.succ x,fderiv ℝ (turn ∘ gradient p) x (axis i)⟫_ℝ) =
      -(∫ x in Ω, G x i * partialTest i p x) := by
    simp only [p, partial_turn hp i]
    have hk : HasCompactSupport (partialTest i p) := k.fderiv_apply ℝ (axis i)
    have hu : tsupport (partialTest i p) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
    exact (curl_derivative u hw (partial_smooth hp i) hk hu i).trans
      (lift_parts hg (partial_smooth hp i) hk hu i)
  change viscousPair u.val (turn ∘ gradient p) =
    -⟪ofTest Ω (gradient p) (continuous_gradient hp) (compact_gradient k),G⟫_ℝ
  rw [viscousPair,Fin.sum_univ_two,h,h,← neg_add,inner_ofTest,
    ← integral_add (integrable_component G 0 (partial_mem hp k 0))
      (integrable_component G 1 (partial_mem hp k 1))]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp [PiLp.inner_apply,Fin.sum_univ_two,partialTest,axis,p,mul_comm]

end LocalizedBoundary
