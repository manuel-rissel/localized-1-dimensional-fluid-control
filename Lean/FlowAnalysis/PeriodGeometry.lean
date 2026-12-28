module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalMean
public import FlowAnalysis.RealSmoothSobolev

@[expose] public section

/-!
# Actual change of the spatial period

For every positive real period, the physical torus is the product of two
actual additive-circle quotients. The coordinate change is a homeomorphism
of these quotients. Smooth periodic physical fields are defined by their
actual functions on the plane, and the velocity rescaling is the actual
function `x ↦ L • v (L⁻¹ • x)`.

The amplitude factor is needed when time is unchanged. This module proves
the geometric, linear and support statements; it makes no claim about a
Sobolev norm on the new torus.
-/

noncomputable section

namespace FlowAnalysis.PeriodGeometry

open Set Periodization RealSmoothSobolev

abbrev Plane := ℝ × ℝ
abbrev Torus (L : ℝ) := Fin 2 → AddCircle L

def toTorus (L : ℝ) (p : Plane) : Torus L :=
  ![(p.1 : AddCircle L), (p.2 : AddCircle L)]

theorem toTorus_continuous (L : ℝ) : Continuous (toTorus L) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' L).comp continuous_fst
  · exact (AddCircle.continuous_mk' L).comp continuous_snd

theorem toTorus_surjective (L : ℝ) : Function.Surjective (toTorus L) := by
  intro q
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (q 0)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (q 1)
  refine ⟨(x, y), ?_⟩
  ext i
  fin_cases i
  · exact hx
  · exact hy

theorem toTorus_shift (L : ℝ) (p : Plane) (n : Lattice) :
    toTorus L (p + shift L n) = toTorus L p := by
  have hz (k : ℤ) : ((L * (k : ℝ) : ℝ) : AddCircle L) = 0 := by
    have he : L * (k : ℝ) = k • L := by simp [mul_comm]
    rw [he, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  ext i
  fin_cases i
  · change ((p.1 + L * (n.1 : ℝ) : ℝ) : AddCircle L) = (p.1 : AddCircle L)
    rw [AddCircle.coe_add, hz, add_zero]
  · change ((p.2 + L * (n.2 : ℝ) : ℝ) : AddCircle L) = (p.2 : AddCircle L)
    rw [AddCircle.coe_add, hz, add_zero]

/-- Scaling is an actual homeomorphism of the quotient spaces. -/
def torusScale {L : ℝ} (hL : 0 < L) : TorusFourier.Torus ≃ₜ Torus L :=
  Homeomorph.piCongrRight (fun _ : Fin 2 =>
    AddCircle.homeomorphAddCircle (1 : ℝ) L one_ne_zero hL.ne')

theorem torusScale_toTorus {L : ℝ} (hL : 0 < L) (p : Plane) :
    torusScale hL (LocalTorusForcing.toTorus p) = toTorus L (L • p) := by
  ext i
  fin_cases i <;> simp [torusScale, LocalTorusForcing.toTorus, toTorus, mul_comm]

theorem torusScale_symm_toTorus {L : ℝ} (hL : 0 < L) (p : Plane) :
    (torusScale hL).symm (toTorus L p) =
      LocalTorusForcing.toTorus (L⁻¹ • p) := by
  ext i
  fin_cases i <;> simp [torusScale, LocalTorusForcing.toTorus, toTorus, mul_comm]

def smoothFields (L : ℝ) : Submodule ℝ (Plane → Plane) where
  carrier := {v | ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ p n, v (p + shift L n) = v p}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' hu hv := ⟨hu.1.add hv.1,
    fun p n => congrArg₂ (· + ·) (hu.2 p n) (hv.2 p n)⟩
  smul_mem' c _ hv := ⟨contDiff_const.smul hv.1,
    fun p n => congrArg (fun z : Plane => c • z) (hv.2 p n)⟩

abbrev Field (L : ℝ) := ↥(smoothFields L)

theorem smooth {L : ℝ} (u : Field L) : ContDiff ℝ (⊤ : ℕ∞) (u : Plane → Plane) :=
  u.2.1

theorem periodic {L : ℝ} (u : Field L) (p : Plane) (n : Lattice) :
    (u : Plane → Plane) (p + shift L n) = (u : Plane → Plane) p := u.2.2 p n

theorem smul_shift (L : ℝ) (n : Lattice) : L • shift 1 n = shift L n := by
  ext <;> simp [shift]

theorem inv_smul_shift {L : ℝ} (hL : 0 < L) (n : Lattice) :
    L⁻¹ • shift L n = shift 1 n := by
  rw [← smul_shift L n, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

/-- Coordinate pullback, without changing the amplitude. -/
def pullback {L : ℝ} (_hL : 0 < L) : Field L →ₗ[ℝ] SmoothField where
  toFun u := ⟨fun p => (u : Plane → Plane) (L • p),
    (smooth u).comp (contDiff_const.fun_smul contDiff_id), by
      intro p n
      dsimp only
      rw [smul_add, smul_shift]
      exact periodic u (L • p) n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pullback_apply {L : ℝ} (hL : 0 < L) (u : Field L) (p : Plane) :
    (pullback hL u : Plane → Plane) p = (u : Plane → Plane) (L • p) := rfl

/-- The physical velocity and force scaling, with time kept fixed. -/
def rescaleLinear {L : ℝ} (hL : 0 < L) : SmoothField →ₗ[ℝ] Field L where
  toFun v := ⟨fun p => L • (v : Plane → Plane) (L⁻¹ • p),
    contDiff_const.fun_smul ((RealSmoothSobolev.smooth v).comp
      (contDiff_const.fun_smul contDiff_id)), by
      intro p n
      dsimp only
      rw [smul_add, inv_smul_shift hL, RealSmoothSobolev.periodic]⟩
  map_add' u v := by
    apply Subtype.ext
    funext p
    exact smul_add L _ _
  map_smul' c v := by
    apply Subtype.ext
    funext p
    exact smul_comm L c _

/-- The inverse divides both the coordinate period and the velocity amplitude. -/
def rescale {L : ℝ} (hL : 0 < L) : SmoothField ≃ₗ[ℝ] Field L where
  toLinearMap := rescaleLinear hL
  invFun u := L⁻¹ • pullback hL u
  left_inv v := by
    apply Subtype.ext
    funext p
    change L⁻¹ • (L • (v : Plane → Plane) (L⁻¹ • (L • p))) = _
    simp only [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  right_inv u := by
    apply Subtype.ext
    funext p
    change L • (L⁻¹ • (u : Plane → Plane) (L • (L⁻¹ • p))) = _
    simp only [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

@[simp] theorem rescale_apply {L : ℝ} (hL : 0 < L) (v : SmoothField) (p : Plane) :
    (rescale hL v : Plane → Plane) p = L • (v : Plane → Plane) (L⁻¹ • p) := rfl

@[simp] theorem rescale_symm_apply {L : ℝ} (hL : 0 < L) (u : Field L) (p : Plane) :
    ((rescale hL).symm u : Plane → Plane) p = L⁻¹ • (u : Plane → Plane) (L • p) := rfl

theorem pullback_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField) :
    pullback hL (rescale hL v) = L • v := by
  apply Subtype.ext
  funext p
  change L • (v : Plane → Plane) (L⁻¹ • (L • p)) = L • (v : Plane → Plane) p
  rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

/-- The genuine continuous quotient representative of a physical period-L field. -/
def quotient {L : ℝ} (hL : 0 < L) (u : Field L) : C(Torus L, Plane) :=
  (PhysicalMean.quotient (pullback hL u) (RealSmoothSobolev.smooth _)
    (RealSmoothSobolev.periodic _)).comp
      ⟨(torusScale hL).symm, (torusScale hL).symm.continuous⟩

@[simp] theorem quotient_toTorus {L : ℝ} (hL : 0 < L) (u : Field L) (p : Plane) :
    quotient hL u (toTorus L p) = (u : Plane → Plane) p := by
  change PhysicalMean.quotient (pullback hL u) _ _
    ((torusScale hL).symm (toTorus L p)) = _
  rw [torusScale_symm_toTorus, PhysicalMean.quotient_toTorus, pullback_apply,
    smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

theorem quotient_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField) (q : Torus L) :
    quotient hL (rescale hL v) q = L • PhysicalMean.quotient v
      (RealSmoothSobolev.smooth v) (RealSmoothSobolev.periodic v) ((torusScale hL).symm q) := by
  obtain ⟨p, rfl⟩ := toTorus_surjective L q
  rw [quotient_toTorus, rescale_apply, torusScale_symm_toTorus,
    PhysicalMean.quotient_toTorus]

/-- Localization is transported for the physical force, before Leray projection. -/
theorem quotient_support_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField)
    {K : Set TorusFourier.Torus} (hK : IsClosed K)
    (hv : tsupport (PhysicalMean.quotient v (RealSmoothSobolev.smooth v)
      (RealSmoothSobolev.periodic v)) ⊆ K) :
    tsupport (quotient hL (rescale hL v)) ⊆ torusScale hL '' K := by
  apply closure_minimal _ ((torusScale hL).isClosedMap _ hK)
  intro q hq
  refine ⟨(torusScale hL).symm q, ?_, (torusScale hL).apply_symm_apply q⟩
  apply hv
  apply subset_tsupport
  intro hz
  have he := quotient_rescale hL v q
  rw [hz, smul_zero] at he
  exact hq he

end FlowAnalysis.PeriodGeometry
