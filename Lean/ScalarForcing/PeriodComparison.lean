module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PressureGrid
public import FlowAnalysis.GlobalVectorCalculus
public import FlowAnalysis.GreenLogarithm

/-! # The two period comparisons in matrix form

The scalar stream identity has the form
x · Y(x) − R₁(x) − R₂(x) = α + βx₁ + γx₂ + k|x|²/2.
Only the explicit factor x changes in the non-polynomial terms.
Differentiating both period differences and using incompressibility
gives the matrix comparison with M = J and M₁ = kJ. Here the angular
coefficient of the first rigid motion has been normalized to one.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.PeriodComparison
open Set Filter FlowAnalysis PhysicalStress GlobalVectorCalculus PressureGrid
open GreenLogarithm (dot)
open scoped Topology

local notation "P" => (ℝ × ℝ)
variable {a k : ℝ} {Y : P → P}

/-- The two-dimensional skew matrix with angular coefficient t. -/
def skew (t : ℝ) : P →L[ℝ] P :=
  t • ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem skew_apply (t : ℝ) (v : P) : skew t v = t • quarterTurn v := rfl

/-- In two dimensions, J Lᵀ = −L J for every traceless matrix L. -/
theorem skew_transpose {p : P} (h : DifferentiableAt ℝ Y p)
    (hd : divergence Y p = 0) (v : P) :
    quarterTurn (dot v (fderiv ℝ Y p (1,0)),dot v (fderiv ℝ Y p (0,1))) =
      -(fderiv ℝ Y p (quarterTurn v)) := by
  let L := fderiv ℝ Y p
  have hx : HasFDerivAt (fun q => (Y q).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p h.hasFDerivAt
  have hy : HasFDerivAt (fun q => (Y q).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p h.hasFDerivAt
  have ht : (fderiv ℝ Y p (1,0)).1 + (fderiv ℝ Y p (0,1)).2 = 0 := by
    unfold divergence directional at hd
    rw [hx.fderiv,hy.fderiv] at hd
    exact hd
  have hv : quarterTurn v = (-v.2) • ((1,0) : P) + v.1 • ((0,1) : P) := by
    ext <;> simp [quarterTurn]
  rw [hv,map_add,map_smul,map_smul]
  ext <;> simp only [quarterTurn,dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -v.2 * ht
  · linear_combination v.1 * ht

/-- Subtraction at both unit periods gives the two component identities.
This is done on the overlap of a horizontal and a vertical strip. -/
theorem differences {R S : P → ℝ} {α β γ : ℝ}
    (hX : ∀ x, Y (x+(1,0)) = Y x ∧ R (x+(1,0)) = R x ∧ S (x+(1,0)) = S x)
    (hY : ∀ x, Y (x+(0,1)) = Y x ∧ R (x+(0,1)) = R x ∧ S (x+(0,1)) = S x)
    (he : ∀ x ∈ grid a, dot x (Y x) - R x - S x =
      α + β * x.1 + γ * x.2 + k * ((x.1 ^ 2 + x.2 ^ 2) / 2)) :
    EqOn Y (fun x => (β + k/2,γ + k/2) + k • x)
      (Ioo a (1/2) ×ˢ Ioo a (1/2)) := by
  intro p hp
  have h := he p (.inl (.inl (.inl ⟨hp.1,trivial⟩)))
  have hx := he (p+(1,0)) (.inl (.inl (.inr ⟨trivial,
    by simpa only [Prod.snd_add,add_zero] using hp.2⟩)))
  have hy := he (p+(0,1)) (.inl (.inl (.inl
    ⟨by simpa only [Prod.fst_add,add_zero] using hp.1,trivial⟩)))
  rw [(hX p).1,(hX p).2.1,(hX p).2.2] at hx
  rw [(hY p).1,(hY p).2.1,(hY p).2.2] at hy
  simp only [dot,Prod.fst_add,Prod.snd_add,add_zero] at h hx hy
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination hx - h
  · linear_combination hy - h

/-- The comparison M₁v = −DY(x) Mv, simultaneously for both basis vectors.
Here M = J is invertible and M₁ = kJ. -/
theorem compare_matrix {b : P}
    (hd : ∀ x, divergence Y x = 0)
    (he : EqOn Y (fun x => b + k • x) (Ioo a (1/2) ×ˢ Ioo a (1/2)))
    {p : P} (hp : p ∈ Ioo a (1/2) ×ˢ Ioo a (1/2)) (v : P) :
    skew k v = -(fderiv ℝ Y p (skew 1 v)) := by
  have hf : HasFDerivAt Y (k • ContinuousLinearMap.id ℝ P) p := by
    apply HasFDerivAt.congr_of_eventuallyEq (((hasFDerivAt_id (𝕜 := ℝ) p).const_smul k).const_add b)
    exact Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp) he
  rw [skew_apply,skew_apply,one_smul]
  rw [← skew_transpose hf.differentiableAt (hd p) v,hf.fderiv]
  ext <;> simp [dot,quarterTurn] <;> ring

/-- Since M is invertible, the matrix comparison fixes DY on the overlap.
Analytic continuation fixes it throughout the connected exterior grid. -/
theorem constant_derivative (hs : a < 1/10)
    (hY : AnalyticOnNhd ℝ Y (grid a))
    (hM : ∀ p ∈ Ioo a (1/2) ×ˢ Ioo a (1/2), ∀ v,
      skew k v = -(fderiv ℝ Y p (skew 1 v))) :
    EqOn (fderiv ℝ Y) (fun _ => (-k) • ContinuousLinearMap.id ℝ P) (grid a) := by
  have hp : (1:ℝ)/4 ∈ Ioo a (1/2) := ⟨by linarith,by norm_num⟩
  have hg : ((1:ℝ)/4,(1:ℝ)/4) ∈ grid a := .inl (.inl (.inl ⟨hp,trivial⟩))
  apply hY.fderiv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (connected_grid hs) hg
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show
    ((1:ℝ)/4,(1:ℝ)/4) ∈ Ioo a (1/2) ×ˢ Ioo a (1/2) from ⟨hp,hp⟩)] with x hx
  apply ContinuousLinearMap.ext
  intro w
  have h := hM x hx (w.2,-w.1)
  have hinv : quarterTurn (w.2,-w.1) = w := by simp [quarterTurn]
  rw [skew_apply,skew_apply,one_smul,hinv] at h
  change fderiv ℝ Y x w = (-k) • w
  rw [neg_smul,h,neg_neg]

/-- A constant derivative makes the field affine. Periodicity removes
both columns of its linear part. -/
theorem constant_of_periodic (hs : a < 1/10)
    (hY : AnalyticOnNhd ℝ Y (grid a))
    (hx : ∀ p, Y (p+(1,0)) = Y p) (hy : ∀ p, Y (p+(0,1)) = Y p)
    {L : P →L[ℝ] P} (hd : EqOn (fderiv ℝ Y) (fun _ => L) (grid a)) :
    ∃ c : P, ∀ x ∈ grid a, Y x = c := by
  have hd' (p : P) (hp : p ∈ grid a) : HasFDerivAt (Y - ⇑L) (0 : P →L[ℝ] P) p := by
    have h := ((hY p hp).differentiableAt.hasFDerivAt.sub L.hasFDerivAt)
    rw [hd hp, sub_self] at h
    exact h
  obtain ⟨c,hc⟩ := (open_grid a).exists_is_const_of_fderiv_eq_zero
    (𝕜 := ℝ) (f := Y - ⇑L) (connected_grid hs)
    (fun p hp => (hd' p hp).differentiableAt.differentiableWithinAt)
    (fun p hp => (hd' p hp).fderiv)
  have hp : (1:ℝ)/4 ∈ Ioo a (1/2) := ⟨by linarith,by norm_num⟩
  let p : P := (1/4,1/4)
  have hg : p ∈ grid a := .inl (.inl (.inl ⟨hp,trivial⟩))
  have col (v : P) (h : Y (p+v) = Y p) (hv : p+v ∈ grid a) : L v = 0 := by
    have he := (hc _ hv).trans (hc p hg).symm
    simp only [Pi.sub_apply,h,map_add] at he
    exact add_left_cancel (show L p + L v = L p + 0 by
      rw [add_zero]
      exact sub_right_injective he)
  have h₁ := col (1,0) (hx p) (.inl (.inl (.inr ⟨trivial,
    by simpa only [Prod.snd_add,add_zero] using (show p.2 ∈ Ioo a (1/2) from hp)⟩)))
  have h₂ := col (0,1) (hy p) (.inl (.inl (.inl
    ⟨by simpa only [Prod.fst_add,add_zero] using (show p.1 ∈ Ioo a (1/2) from hp),trivial⟩)))
  refine ⟨c,fun x h => ?_⟩
  have hL : L x = 0 := by
    conv_lhs => rw [show x = x.1 • ((1,0) : P) + x.2 • ((0,1) : P) by ext <;> simp]
    rw [map_add,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,add_zero]
  simpa only [Pi.sub_apply,hL,sub_zero] using hc x h

end ControlFoundations.ScalarForcing.PeriodComparison
