module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Scale
public import Planar.Linearised.Torus.MultiplierFormula

/-! # The nonlocal term of (A.17) at every Sobolev order

The first component stores vorticity. The second component is ignored
by inverse curl. In particular the argument works without imposing zero
mean on the scalar or its source. We use the physical Biot–Savart operator
and identify its order-raising representative coefficient by coefficient.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusCurl
open RealSmoothSobolev (Space)
open VorticityFourier ControlFoundations.SobolevNorm
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 360000

variable {S : ℝ} {Y : ℝ → C(Torus,Plane)}

theorem physical_lower (m n : ℕ) (h : m ≤ n) (v : Space n) :
    physical m (RealSobolevScale.lower m n h v) = physical n v := by
  apply (PeriodL2.pullback period_pos).injective
  rw [physical_pullback,physical_pullback]
  exact DFunLike.congr_fun (RealSobolevScale.toL2_lower m n h) v

theorem scalar_lower (m n : ℕ) (h : m ≤ n) (v : Space n) :
    scalar m (RealSobolevScale.lower m n h v) = scalar n v := by
  unfold scalar
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,physical_lower]
  rfl

private def fullBiot (m : ℕ) (v : Space m) : TorusSobolev.Sobolev ((m:ℝ)+1) :=
  (period : ℂ) • biot m (Nat.cast_nonneg _) v.val

private theorem fullBiot_value (m : ℕ) (v : Space m) :
    (fullBiot m v).val = PeriodL2.pullback period_pos (K (physical m v)) := by
  apply TorusFourier.fourier.injective
  apply lp.ext
  funext k
  change TorusFourier.fourier ((period : ℂ) • (biot m (Nat.cast_nonneg _) v.val).val) k =
    modes (K (physical m v)) k
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply,biot_fourier,modes_K]
  unfold modes
  rw [physical_pullback]

private theorem scale_norm {a b : ℝ} (h : a = b)
    (x : TorusSobolev.Sobolev a) (y : TorusSobolev.Sobolev b) (he : x.val = y.val) :
    ‖x‖ = ‖y‖ := by
  subst b
  rw [show x = y from Subtype.ext he]

theorem K_gain (m : ℕ) (v : Space m) : MemHs (m+1) (K (physical m v)) := by
  apply (memHs_iff_subspace _ _).mpr
  change TorusSobolev.HasOrder ((m+1:ℕ):ℝ) (PeriodL2.pullback period_pos (K (physical m v)))
  rw [Nat.cast_succ, ← fullBiot_value]
  exact (fullBiot m v).property

theorem exists_vector (m : ℕ) (v : Space m) :
    ∃ u, physical (m+1) u = K (physical m v) :=
  (physical_range_iff _ _).mpr ⟨(K_velocity (physical_real m v)).1,K_gain m v⟩

def biotValue (m : ℕ) (v : Space m) : Space (m+1) := (exists_vector m v).choose

private theorem vector_value (m : ℕ) (v : Space m) :
    physical (m+1) (biotValue m v) = K (physical m v) := (exists_vector m v).choose_spec

private theorem vector_coe (m : ℕ) (v : Space m) :
    (biotValue m v).val.val = (fullBiot m v).val := by
  rw [← physical_pullback,vector_value,fullBiot_value]

theorem vector_bound (m : ℕ) (v : Space m) :
    ‖biotValue m v‖ ≤ (period * 2) * ‖v‖ := by
  change ‖(biotValue m v).val‖ ≤ _
  rw [scale_norm (Nat.cast_succ m : ((m+1:ℕ):ℝ) = _) (biotValue m v).val (fullBiot m v) (vector_coe m v),
    fullBiot,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos period_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left (biot_norm_le (m : ℝ) (Nat.cast_nonneg m) v.val) period_pos.le

def reconstruct (m : ℕ) : Space m →L[ℝ] Space (m+1) :=
  LinearMap.mkContinuous
    { toFun := biotValue m
      map_add' := by
        intro u v
        apply physical_injective (m+1)
        rw [vector_value,map_add,map_add,map_add,vector_value,vector_value]
      map_smul' := by
        intro r v
        apply physical_injective (m+1)
        simp only [RingHom.id_apply,vector_value,map_smul] }
    (period * 2) (vector_bound m)

theorem reconstruct_physical (m : ℕ) (v : Space m) :
    physical (m+1) (reconstruct m v) = K (encode (scalar m v)) := by
  rw [show physical (m+1) (reconstruct m v) = K (physical m v) from vector_value m v]
  apply modes_ext
  intro k
  rw [modes_K,modes_K]
  have h : modes (encode (scalar m v)) k 0 = modes (physical m v) k 0 := by
    change (UnitAddTorus.mFourierBasis (d := Fin 2)).repr
      (PeriodL2.scalarPullback period_pos (encode (scalar m v) 0)) k = _
    rw [encode_scalar_zero]
    rfl
  congr 1
  ext i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,biotMultiplier_apply_zero,
    biotMultiplier_apply_one,h]

/-- Uniform bound and strong continuity in the same order as the input. -/
def correction (h : SmoothPath S Y) (m : ℕ) : Perturbation S (Space m) :=
  let J := (RealSobolevScale.lower m (m+1) (Nat.le_succ m)).comp (reconstruct m)
  let M := multiplier h m
  { op t := (M.op t).comp J
    strong := M.strong.comp (continuous_fst.prodMk (J.continuous.comp continuous_snd))
    bound := M.bound * ‖J‖
    nonneg := mul_nonneg M.nonneg (norm_nonneg J)
    estimate t := ((M.op t).opNorm_comp_le J).trans
      (mul_le_mul_of_nonneg_right (M.estimate t) (norm_nonneg J)) }

theorem correction_physical (h : SmoothPath S Y) (m : ℕ) (t : Time S) (v : Space m) :
    physical m ((correction h m).op t v) = encode ((perturbation h).op t (scalar m v)) := by
  refine multiplier_K h m t (RealSobolevScale.lower m (m+1) (Nat.le_succ m)
    (reconstruct m v)) (scalar m v) ?_
  rw [physical_lower,reconstruct_physical]

theorem correction_scalar (h : SmoothPath S Y) (m : ℕ) (t : Time S) (v : Space m) :
    scalar m ((correction h m).op t v) = (perturbation h).op t (scalar m v) :=
  scalar_encode m (correction_physical h m t v)

end Planar.Linearised.Periodic
