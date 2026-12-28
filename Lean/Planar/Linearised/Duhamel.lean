module

public import Planar.Linearised.Evolution
public import Planar.Linearised.Triangle

/-! # Variation of constants for the full evolution

The triangle identity handles both orders of the initial and final
time. This proof requires strong continuity only.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Kernel
open MeasureTheory Set Function
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable (K : Kernel S E) (N : Perturbation S E)
set_option maxHeartbeats 1800000

theorem homogeneous_eq (x : E) (s t : I) :
    (K.evolution N).op t s x = K.op t s x -
      ∫ r in (s:ℝ)..(t:ℝ), K.carry t (fun a => N.op a ((K.evolution N).op a s x)) r := by
  simp only [evolution_apply]
  have h := (K.equation_A_17 N x 0 s).2 t
  simpa [carry] using h

def response (g : C(I,E)) (s t : I) :=
  ∫ a in (s:ℝ)..(t:ℝ), (K.evolution N).carry t g a

omit [CompleteSpace E] in
theorem carry_joint (g : C(I,E)) : Continuous (uncurry (K.carry · g)) :=
  K.strong.comp ((continuous_fst.prodMk (K.clip_continuous.comp continuous_snd)).prodMk
    (g.continuous.comp (K.clip_continuous.comp continuous_snd)))

theorem response_continuous (g : C(I,E)) (s : I) : Continuous (K.response N g s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (s:ℝ)) ((K.evolution N).carry_joint g) continuous_subtype_val

theorem response_eq (g : C(I,E)) (s t : I) :
    K.response N g s t = (∫ a in (s:ℝ)..(t:ℝ), K.carry t g a) -
      ∫ r in (s:ℝ)..(t:ℝ), K.carry t (fun u => N.op u (K.response N g s u)) r := by
  let V := K.evolution N
  let f (r a : ℝ) := K.op t (K.clip r) (N.op (K.clip r) (V.carry (K.clip r) g a))
  have hc := K.clip_continuous.comp (continuous_fst : Continuous (Prod.fst (α := ℝ) (β := ℝ)))
  have hf : Continuous (uncurry f) :=
    K.strong.comp ((continuous_const.prodMk hc).prodMk
      (N.strong.comp (hc.prodMk ((V.carry_joint g).comp (hc.prodMk continuous_snd)))))
  have he : (∫ r in (s:ℝ)..(t:ℝ), K.carry t (fun u => N.op u (K.response N g s u)) r) =
      ∫ a in (s:ℝ)..(t:ℝ), ∫ r in a..(t:ℝ), f r a := by
    rw [← triangle _ _ hf]
    apply intervalIntegral.integral_congr
    intro r hr
    let L := (K.op t (K.clip r)).comp (N.op (K.clip r))
    have h := L.intervalIntegral_comp_comm
      ((V.carry_continuous (K.clip r) g.continuous).intervalIntegrable (μ := volume) s r)
    change L (∫ a in (s:ℝ)..(K.clip r:ℝ), V.carry (K.clip r) g a) = _
    rw [K.between s t hr]
    exact h.symm
  rw [he]
  have hp : Continuous fun a => ∫ r in a..(t:ℝ), f r a := by
    have hq := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (t:ℝ)) (f := fun a r => f r a) (hf.comp continuous_swap) continuous_id
    exact hq.neg.congr fun a => (intervalIntegral.integral_symm (t:ℝ) a).symm
  rw [← intervalIntegral.integral_sub ((K.carry_continuous t g.continuous).intervalIntegrable _ _)
    (hp.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro a ha
  change V.op t (K.clip a) (g (K.clip a)) = _
  have hh := K.homogeneous_eq N (g (K.clip a)) (K.clip a) t
  rw [K.between s t ha] at hh
  exact hh

theorem duhamel (x : E) (g : C(I,E)) (s t : I) :
    K.run N x g (s,t) = (K.evolution N).op t s x +
      ∫ r in (s:ℝ)..(t:ℝ), (K.evolution N).carry t g r := by
  let V := K.evolution N
  have hv : Continuous fun r => V.op r s x :=
    V.strong.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hw := K.response_continuous N g s
  have h : K.Mild N x g s (fun r => V.op r s x + K.response N g s r) := by
    refine ⟨hv.add hw,fun u => ?_⟩
    dsimp only
    conv_lhs => rw [show V.op u s x = _ from K.homogeneous_eq N x s u,K.response_eq N g s u]
    have hi := (K.carry_continuous u (N.strong.comp (continuous_id.prodMk hv))).intervalIntegrable
      (μ := volume) s u
    have hj := (K.carry_continuous u (N.strong.comp (continuous_id.prodMk hw))).intervalIntegrable
      (μ := volume) s u
    have hsum := intervalIntegral.integral_add hi hj
    simp only [carry,map_add,comp_apply,id_eq,V] at hsum ⊢
    rw [hsum]
    abel
  exact congrFun ((K.equation_A_17 N x g s).unique h) t

end Planar.Linearised.Kernel
