module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Analytic dependence via a triangular inverse

The input space can be incomplete. Only the lifted parameter and
the equation space need Banach norms. No continuity of the selected
solutions is assumed in advance.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter
open scoped Topology

variable {A E X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An injective analytic map with invertible differential admits analytic
lifting of any given analytic curve or family in its range. -/
theorem analytic_lift [CompleteSpace E] {f : E → E} (hf : AnalyticOnNhd ℝ f univ)
    (hi : Function.Injective f) (hb : ∀ x, Function.Bijective (fderiv ℝ f x))
    {u : X → E} {g : X → E} (hg : AnalyticOnNhd ℝ g univ) (he : ∀ x, f (u x) = g x) :
    AnalyticOnNhd ℝ u univ := by
  intro x hx
  let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (u x))
    (LinearMap.ker_eq_bot.mpr (hb _).1) (LinearMap.range_eq_top.mpr (hb _).2)
  have hd : HasStrictFDerivAt f (D : E →L[ℝ] E) (u x) :=
    (hf _ (mem_univ _)).hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have h₀ : u x ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have ha : AnalyticAt ℝ R.symm (f (u x)) :=
    R.analyticAt_symm' (i := D) h₀ (hf _ (mem_univ _)) rfl
  have ht : g x ∈ R.target := he x ▸ R.map_source h₀
  rw [he x] at ha
  apply (ha.comp (hg x hx)).congr
  filter_upwards [(hg x hx).continuousAt.eventually (R.open_target.mem_nhds ht)] with y hy
  exact hi ((R.right_inv hy).trans (he y).symm)

private theorem triangular (D : A × E →L[ℝ] E) (hb : Function.Bijective (fun v => D (0,v))) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ A E).prod D) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he : a = b := congrArg Prod.fst h
    subst b
    have hd : D (a,x) = D (a,y) := congrArg Prod.snd h
    have split (w : E) : D (a,w) = D (a,0) + D (0,w) := by rw [← map_add]; simp
    rw [split x,split y] at hd
    exact Prod.ext rfl (hb.1 (add_left_cancel hd))
  · rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := hb.2 (b - D (a,0))
    refine ⟨(a,v),Prod.ext rfl ?_⟩
    change D (a,v) = b
    change D (0,v) = _ at hv
    have split : D (a,v) = D (a,0) + D (0,v) := by rw [← map_add]; simp
    rw [split,hv]
    abel

/-- Analytic solution dependence for a parameterized nonlinear equation,
using only invertibility in the unknown. -/
theorem analytic_fibres [CompleteSpace A] [CompleteSpace E] {f : A → E → E}
    (hf : AnalyticOnNhd ℝ (Function.uncurry f) univ)
    (hi : ∀ a, Function.Injective (f a))
    (hb : ∀ a x, Function.Bijective (fderiv ℝ (f a) x))
    {u : X → E} {r : X → A} {g : X → E}
    (hr : AnalyticOnNhd ℝ r univ) (hg : AnalyticOnNhd ℝ g univ)
    (he : ∀ x, f (r x) (u x) = g x) : AnalyticOnNhd ℝ u univ := by
  let F := fun p : A × E => (p.1, f p.1 p.2)
  have ha : AnalyticOnNhd ℝ F univ := fun p hp => analyticAt_fst.prod (hf p hp)
  have hinj : Function.Injective F := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have h' : a = b := congrArg Prod.fst h
    subst b
    exact Prod.ext rfl (hi a (congrArg Prod.snd h))
  have hbij (p : A × E) : Function.Bijective (fderiv ℝ F p) := by
    obtain ⟨a,x⟩ := p
    have hd := (hf (a,x) (mem_univ _)).differentiableAt.hasFDerivAt
    have hd' := hd.comp (f := fun y => (a,y)) x
      ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
    have heq : fderiv ℝ F (a,x) = _ := (hasFDerivAt_fst.prodMk hd).fderiv
    rw [heq]
    apply triangular
    have h := hb a x
    rw [show fderiv ℝ (f a) x = _ from hd'.fderiv] at h
    exact h
  have hu := analytic_lift ha hinj hbij (u := fun x => (r x,u x))
    (g := fun x => (r x,g x)) (fun x hx => (hr x hx).prod (hg x hx))
    (fun x => Prod.ext rfl (he x))
  exact fun x hx => analyticAt_snd.comp (hu x hx)

end SingleControl.EndpointRank
