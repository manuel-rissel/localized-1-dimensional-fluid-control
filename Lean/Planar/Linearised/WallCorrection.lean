module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallMultiplier
public import Planar.Linearised.WallBoundsBiot

/-! # The nonlocal Euler operator on the bounded-domain Sobolev scale -/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open Planar.Linearised.Wall.Sobolev
open scoped ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S)
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 850000

theorem gradient_smooth (hv : ContDiff ℝ ∞ (Function.uncurry V)) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => gradient (planarCurl (V p.1)) p.2 i) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Plane => planarCurl (V p.1))) :=
    (moving_curl hv).comp (contDiff_fst.fst.prodMk contDiff_snd)
  fin_cases i
  · simp only [Fin.zero_eta,gradient_zero]
    exact h.fderiv_apply contDiff_snd contDiff_const (by simp)
  · simp only [Fin.mk_one,gradient_one]
    exact h.fderiv_apply contDiff_snd contDiff_const (by simp)

private theorem combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Fin 2 → Perturbation S E) (K : Fin 2 → E →L[ℝ] E) :
    ∃ N : Perturbation S E, ∀ t v,
      N.op t v = (M 0).op t (K 0 v) + (M 1).op t (K 1 v) := by
  let L := fun (i : Fin 2) (t : I) => ((M i).op t).comp (K i)
  have hc (i : Fin 2) : Continuous (fun p : I × E => L i p.1 p.2) :=
    (M i).strong.comp (continuous_fst.prodMk ((K i).continuous.comp continuous_snd))
  have hb (i : Fin 2) (t : I) : ‖L i t‖ ≤ (M i).bound * ‖K i‖ :=
    (((M i).op t).opNorm_comp_le (K i)).trans
      (mul_le_mul_of_nonneg_right ((M i).estimate t) (norm_nonneg _))
  exact ⟨⟨fun t => L 0 t + L 1 t, (hc 0).add (hc 1),
    (M 0).bound * ‖K 0‖ + (M 1).bound * ‖K 1‖,
    add_nonneg (mul_nonneg (M 0).nonneg (norm_nonneg _))
      (mul_nonneg (M 1).nonneg (norm_nonneg _)),
    fun t => (norm_add_le _ _).trans (add_le_add (hb 0 t) (hb 1 t))⟩,fun _ _ => rfl⟩

/-- The nonlocal term in Hᵐ is bounded uniformly in time, is strongly
continuous, and restricts to the prescribed L² operator. -/
theorem correction_exists (hv : ContDiff ℝ ∞ (Function.uncurry V)) (m : ℕ) :
    ∃ N : Perturbation S (State dom m), ∀ t w,
      scalar dom m (N.op t w) = A.N.op t (scalar dom m w) := by
  choose M hM using fun i => Sobolev.multiplier_ae dom S
    (a := fun t x => gradient (planarCurl (V t)) x i) (gradient_smooth hv i) m
  choose K hK using biot dom m
  obtain ⟨N,hN⟩ := combine M K
  refine ⟨N,?_⟩
  intro t w
  rw [hN,map_add]
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (A.formula t _).symm
  let u := curlVelocity dom (scalar dom m w)
  have he (i : Fin 2) : ⇑(scalar dom m ((M i).op t (K i w))) =ᵐ[μΩ] fun x =>
      gradient (planarCurl (V t)) x i * u x i := by
    refine (hM i t (K i w)).trans ?_
    rw [hK]
    filter_upwards [component_ae Ω i u] with x hx
    exact congrArg (gradient (planarCurl (V t)) x i * ·) hx
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [he 0,he 1] with x h0 h1
  simp only [Pi.add_apply,h0,h1,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  simp only [u]

def correction (hv : ContDiff ℝ ∞ (Function.uncurry V)) (m : ℕ) : Perturbation S (State dom m) :=
  (A.correction_exists hv m).choose

theorem correction_scalar (hv : ContDiff ℝ ∞ (Function.uncurry V)) (m : ℕ) (t : I)
    (v : State dom m) :
    scalar dom m ((A.correction hv m).op t v) = A.N.op t (scalar dom m v) :=
  (A.correction_exists hv m).choose_spec t v

end Planar.Linearised.Wall.Operators
