module

public import Planar.Linearised.Restart

/-! # A bounded linear evolution on the full time square -/
@[expose] public noncomputable section
namespace Planar.Linearised.Kernel
open Set MeasureTheory
open scoped Interval
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
local notation "Path" => C(I × I,E)
set_option maxHeartbeats 1500000
variable (K : Kernel S E)

theorem solve_unique (u v : Path) (h : v = u + K.step v) : K.solve u = v := by
  ext p
  refine K.unique_at _ _ p.1 (fun t => ?_) p.2
  rw [map_sub]
  conv_lhs =>
    lhs; rw [K.solve_eq]
  have he := DFunLike.congr_fun h (p.1,t)
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply] at he ⊢
  rw [he]
  abel

theorem solve_le (u : Path) : ‖K.solve u‖ ≤ Real.exp (K.bound*S) * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  rintro ⟨s,t⟩
  exact (K.solve_bound u s t (fun r _ => u.norm_coe_le_norm _)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (length_le s t) K.nonneg)) (norm_nonneg _))

def resolvent : Path →L[ℝ] Path :=
  LinearMap.mkContinuous (f := {
    toFun := K.solve
    map_add' := by
      intro u v
      apply K.solve_unique
      rw [map_add]
      conv_lhs => rw [K.solve_eq u,K.solve_eq v]
      abel
    map_smul' := by
      intro c v
      change K.solve (c • v) = c • K.solve v
      apply K.solve_unique
      rw [map_smul]
      conv_lhs => rw [K.solve_eq v,smul_add] }) _ K.solve_le

def seed : E →L[ℝ] Path :=
  LinearMap.mkContinuous (f := {
    toFun := fun x => ⟨fun p => K.op p.2 p.1 x,K.strong.comp
      ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)⟩
    map_add' := fun x y => ContinuousMap.ext fun p => map_add (K.op p.2 p.1) x y
    map_smul' := fun c x => ContinuousMap.ext fun p => map_smul (K.op p.2 p.1) c x })
    K.bound fun x => (ContinuousMap.norm_le _ (mul_nonneg K.nonneg (norm_nonneg _))).mpr
      (fun p => ((K.op p.2 p.1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (K.estimate _ _) (norm_nonneg _)))

variable (N : Perturbation S E)

def homogeneous : E →L[ℝ] Path := (K.correction N).resolvent.comp K.seed

theorem homogeneous_apply (x : E) : K.homogeneous N x = K.run N x 0 := by
  have he : K.data x 0 = K.seed x := by
    ext p
    change K.op p.2 p.1 x + (∫ r in (p.1:ℝ)..(p.2:ℝ), K.carry p.2 0 r) = K.op p.2 p.1 x
    simp [carry]
  rw [run,he]
  rfl

/-- The homogeneous linearised evolution, jointly strongly continuous even
across the diagonal. Its bound is uniform in the two time variables. -/
def evolution : Kernel S E where
  time := K.time
  op t s := (ContinuousMap.evalCLM ℝ (M := E) (s,t)).comp (K.homogeneous N)
  strong := ((K.homogeneous N).continuous.comp continuous_snd).eval
    (continuous_fst.snd.prodMk continuous_fst.fst)
  bound := ‖K.homogeneous N‖
  nonneg := norm_nonneg (K.homogeneous N)
  estimate t s := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (K.homogeneous N))
    intro x
    exact ((K.homogeneous N x).norm_coe_le_norm (s,t)).trans ((K.homogeneous N).le_opNorm x)

theorem evolution_apply (t s : I) (x : E) :
    (K.evolution N).op t s x = K.run N x 0 (s,t) :=
  DFunLike.congr_fun (K.homogeneous_apply N x) (s,t)

theorem evolution_laws (hu : K.Transport) : (K.evolution N).Transport where
  diag t x := (K.evolution_apply N t t x).trans ((K.equation_A_17 N x 0 t).initial hu)
  comp t r s x := by rw [evolution_apply,evolution_apply,evolution_apply,run_restart hu]

end Planar.Linearised.Kernel
