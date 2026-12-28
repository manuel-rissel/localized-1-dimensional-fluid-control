module
public import SingleControl.EndpointRankImplicit

/-! # Inverting the quadratic transport residual

The exchange identity rewrites the derivative in the transported
velocity as an operator on just the vorticity increment. It also works
with two different trajectories, yielding global injectivity.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set

variable {A E X Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def quadratic (B : A →L[ℝ] Z →L[ℝ] E) (M : E →L[ℝ] A) (W : E →L[ℝ] Z)
    (z : Z) (a : A) (f : E) : E := f - B (a + M f) (z + W f)

variable (B : A →L[ℝ] Z →L[ℝ] E) (M : E →L[ℝ] A) (W : E →L[ℝ] Z) (z : Z)

theorem quadratic_analytic : AnalyticOnNhd ℝ (Function.uncurry (quadratic B M W z)) univ := by
  intro p _
  have hm : AnalyticAt ℝ (fun p : A × E => p.1 + M p.2) p :=
    analyticAt_fst.add ((M.analyticAt _).comp analyticAt_snd)
  have hw : AnalyticAt ℝ (fun p : A × E => z + W p.2) p :=
    analyticAt_const.add ((W.analyticAt _).comp analyticAt_snd)
  exact analyticAt_snd.sub ((B.analyticAt_bilinear _).comp₂ hm hw)

variable {N : E → A}
  (cross : ∀ f g, B (M f) (z + W g) = B (N g) (W f))
  (inv : ∀ a, Function.Bijective (ContinuousLinearMap.id ℝ E - (B a).comp W))

include cross in
theorem quadratic_secant (a : A) (f g : E) :
    quadratic B M W z a f - quadratic B M W z a g =
      (ContinuousLinearMap.id ℝ E - (B (a + M f + N g)).comp W) (f-g) := by
  rw [sub_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    map_add B (a + M f),add_apply,← cross (f-g) g]
  simp only [quadratic,map_sub,map_add,add_apply,sub_apply]
  abel

include cross in
theorem quadratic_derivative (a : A) (f : E) :
    fderiv ℝ (quadratic B M W z a) f =
      ContinuousLinearMap.id ℝ E - (B (a + M f + N f)).comp W := by
  have hd := (B.hasFDerivAt (x := a + M f)).comp f (M.hasFDerivAt.const_add a)
  have hw := (W.hasFDerivAt (x := f)).const_add z
  have hh : HasFDerivAt (quadratic B M W z a)
      (ContinuousLinearMap.id ℝ E - ((B (a + M f)).comp W + (B.comp M).flip (z + W f))) f :=
    (hasFDerivAt_id f).sub (hd.clm_apply hw)
  rw [hh.fderiv]
  congr 1
  ext u
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,cross u f,map_add B (a + M f)]

include cross inv in
theorem quadratic_injective (a : A) : Function.Injective (quadratic B M W z a) := by
  intro f g h
  have he := sub_eq_zero.mpr h
  rw [quadratic_secant B M W z cross] at he
  exact sub_eq_zero.mp ((inv _).1 (he.trans (map_zero _).symm))

include cross inv in
theorem quadratic_dependence [CompleteSpace A] [CompleteSpace E]
    {u : X → E} {r : X → A} {g : X → E} (hr : AnalyticOnNhd ℝ r univ)
    (hg : AnalyticOnNhd ℝ g univ) (he : ∀ x, quadratic B M W z (r x) (u x) = g x) :
    AnalyticOnNhd ℝ u univ := by
  refine analytic_fibres (quadratic_analytic B M W z)
    (quadratic_injective B M W z cross inv) (fun a f => ?_) hr hg he
  rw [quadratic_derivative B M W z cross]
  exact inv _

end SingleControl.EndpointRank
