module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Classical local Killing rigidity

This file proves the local rigidity assertion using actual Fréchet derivatives.
The derivative of a `C²` field whose symmetric gradient vanishes is constant
on each connected open set. Consequently the field is affine, with a skew
linear part. The two-dimensional specialization identifies this part with a
scalar multiple of the quarter-turn.

These are classical-function statements. Distributional Killing rigidity
is treated in the distribution modules.
-/

open Set Filter
open scoped Topology

namespace FlowAnalysis.KillingRigidity

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual symmetric gradient vanishes, expressed independently of a basis. -/
def IsKillingOn (z : E → E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ v w : E,
    inner ℝ (fderiv ℝ z x v) w + inner ℝ (fderiv ℝ z x w) v = 0

/-- Differentiating the Killing equation gives skewness in the two last
arguments of the actual second derivative. -/
theorem differentiated_killing {z : E → E} {s : Set E}
    (hs : IsOpen s) (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s)
    {x : E} (hx : x ∈ s) (u v w : E) :
    inner ℝ (fderiv ℝ (fderiv ℝ z) x u v) w +
      inner ℝ (fderiv ℝ (fderiv ℝ z) x u w) v = 0 := by
  have hzAt : ContDiffAt ℝ 2 z x := (hz x hx).contDiffAt (hs.mem_nhds hx)
  have hDz : DifferentiableAt ℝ (fderiv ℝ z) x :=
    (hzAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ (fun y => fderiv ℝ z y v) x :=
    hDz.clm_apply (differentiableAt_const v)
  have hw : DifferentiableAt ℝ (fun y => fderiv ℝ z y w) x :=
    hDz.clm_apply (differentiableAt_const w)
  have heq : (fun y => inner ℝ (fderiv ℝ z y v) w +
      inner ℝ (fderiv ℝ z y w) v) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hk y hy v w
  have heq' := congrArg (fun L : E →L[ℝ] ℝ => L u) heq.fderiv_eq
  rw [fderiv_fun_add (hv.inner ℝ (differentiableAt_const w))
    (hw.inner ℝ (differentiableAt_const v)), add_apply,
    fderiv_inner_apply ℝ hv (differentiableAt_const w),
    fderiv_inner_apply ℝ hw (differentiableAt_const v)] at heq'
  simpa [fderiv_clm_apply hDz (differentiableAt_const v),
    fderiv_clm_apply hDz (differentiableAt_const w)] using heq'

/-- A symmetric bilinear tensor that is skew in its last two slots after
pairing with the inner product vanishes. This is the cyclic cancellation
behind the distributional Hessian identity. -/
theorem symmetric_skew_tensor_eq_zero
    (H : E →L[ℝ] E →L[ℝ] E)
    (hsym : ∀ u v, H u v = H v u)
    (hskew : ∀ u v w, inner ℝ (H u v) w + inner ℝ (H u w) v = 0) : H = 0 := by
  have hzero : ∀ u v w, inner ℝ (H u v) w = 0 := by
    intro u v w
    have h₁ := hskew u v w
    have h₂ := hskew v w u
    have h₃ := hskew w u v
    rw [hsym u w] at h₁
    rw [hsym v u] at h₂
    rw [hsym w v] at h₃
    linarith
  ext u v
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simpa using hzero u v (H u v)

/-- Every actual second derivative of a `C²` Killing field is zero. -/
theorem hessian_eq_zero {z : E → E} {s : Set E}
    (hs : IsOpen s) (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s)
    {x : E} (hx : x ∈ s) : fderiv ℝ (fderiv ℝ z) x = 0 := by
  apply symmetric_skew_tensor_eq_zero
  · exact ((hz x hx).contDiffAt (hs.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  · exact differentiated_killing hs hz hk hx

/-- On a connected open set the derivative of a `C²` Killing field is a
single continuous linear map. This is an application of the actual mean
value theorem, not an assumed affine conclusion. -/
theorem derivative_constant {z : E → E} {s : Set E}
    (hs : IsOpen s) (hc : IsPreconnected s)
    (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s) :
    ∃ L : E →L[ℝ] E, ∀ x ∈ s, fderiv ℝ z x = L := by
  apply hs.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc
  · intro x hx
    exact (((hz x hx).contDiffAt (hs.mem_nhds hx)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.differentiableWithinAt
  · intro x hx
    exact hessian_eq_zero hs hz hk hx

/-- A `C²` Killing field is affine on a connected open set. -/
theorem affine_of_isKillingOn {z : E → E} {s : Set E}
    (hs : IsOpen s) (hc : IsPreconnected s)
    (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s) :
    ∃ c : E, ∃ L : E →L[ℝ] E, ∀ x ∈ s, z x = c + L x := by
  obtain ⟨L, hL⟩ := derivative_constant hs hc hz hk
  obtain ⟨c, hconst⟩ := hs.exists_eq_add_of_fderiv_eq hc
    (hz.differentiableOn (by norm_num)) L.differentiable.differentiableOn
    (fun x hx => by simpa using hL x hx)
  exact ⟨c, L, fun x hx => by simpa [add_comm] using hconst hx⟩

/-- The affine linear part is skew when the connected open set is nonempty. -/
theorem affine_skew_of_isKillingOn {z : E → E} {s : Set E}
    (hs : IsOpen s) (hc : IsPreconnected s) (hne : s.Nonempty)
    (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s) :
    ∃ c : E, ∃ L : E →L[ℝ] E,
      (∀ x ∈ s, z x = c + L x) ∧
      (∀ v w, inner ℝ (L v) w + inner ℝ (L w) v = 0) := by
  obtain ⟨L, hL⟩ := derivative_constant hs hc hz hk
  obtain ⟨c, hconst⟩ := hs.exists_eq_add_of_fderiv_eq hc
    (hz.differentiableOn (by norm_num)) L.differentiable.differentiableOn
    (fun x hx => by simpa using hL x hx)
  refine ⟨c, L, ?_, ?_⟩
  · exact fun x hx => by simpa [add_comm] using hconst hx
  · obtain ⟨x, hx⟩ := hne
    intro v w
    simpa [hL x hx] using hk x hx v w

end InnerProductSpace

/-- The Euclidean plane, equipped with its standard inner product. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The positive quarter-turn `J(x₀,x₁)=(-x₁,x₀)`. -/
def quarterTurn (x : Plane) : Plane := WithLp.toLp 2 ![-x 1, x 0]

@[simp] theorem quarterTurn_zero (x : Plane) : quarterTurn x 0 = -x 1 := rfl
@[simp] theorem quarterTurn_one (x : Plane) : quarterTurn x 1 = x 0 := rfl

/-- Every skew linear map on the Euclidean plane is a multiple of `J`.
The proof evaluates skewness on the two coordinate unit vectors and then
expands an arbitrary vector in that basis. -/
theorem planar_skew_eq_rotation (L : Plane →L[ℝ] Plane)
    (hL : ∀ v w, inner ℝ (L v) w + inner ℝ (L w) v = 0) :
    ∃ β : ℝ, ∀ x : Plane, L x = β • quarterTurn x := by
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  have h₀ : L e₀ 0 = 0 := by
    have h := hL e₀ e₀
    simp only [e₀, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h
    linarith
  have h₁ : L e₁ 1 = 0 := by
    have h := hL e₁ e₁
    simp only [e₁, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h
    linarith
  have hcross : L e₀ 1 + L e₁ 0 = 0 := by
    simpa only [e₀, e₁, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      using hL e₀ e₁
  refine ⟨L e₀ 1, ?_⟩
  intro x
  have hexpand : x = x 0 • e₀ + x 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hLx := congrArg L hexpand
  rw [map_add, map_smul, map_smul] at hLx
  rw [hLx]
  ext i
  fin_cases i
  · change x 0 * L e₀ 0 + x 1 * L e₁ 0 = L e₀ 1 * (-x 1)
    have hcross' : L e₁ 0 = -(L e₀ 1) := by linarith
    rw [h₀, hcross']
    ring
  · change x 0 * L e₀ 1 + x 1 * L e₁ 1 = L e₀ 1 * x 0
    rw [h₁]
    ring

/-- The classical planar local rigidity theorem on any nonempty connected
open set. In particular, it applies to each open Euclidean ball. -/
theorem planar_rigidity {z : Plane → Plane} {s : Set Plane}
    (hs : IsOpen s) (hc : IsPreconnected s) (hne : s.Nonempty)
    (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s) :
    ∃ c : Plane, ∃ β : ℝ, ∀ x ∈ s, z x = c + β • quarterTurn x := by
  obtain ⟨c, L, hzaff, hL⟩ := affine_skew_of_isKillingOn hs hc hne hz hk
  obtain ⟨β, hβ⟩ := planar_skew_eq_rotation L hL
  exact ⟨c, β, fun x hx => by rw [hzaff x hx, hβ x]⟩

/-- The same theorem in this construction's scalar coordinate notation. -/
theorem planar_rigidity_coordinates {z : Plane → Plane} {s : Set Plane}
    (hs : IsOpen s) (hc : IsPreconnected s) (hne : s.Nonempty)
    (hz : ContDiffOn ℝ 2 z s) (hk : IsKillingOn z s) :
    ∃ a b β : ℝ, ∀ x ∈ s,
      z x 0 = a - β * x 1 ∧ z x 1 = b + β * x 0 := by
  obtain ⟨c, β, h⟩ := planar_rigidity hs hc hne hz hk
  refine ⟨c 0, c 1, β, fun x hx => ?_⟩
  rw [h x hx]
  constructor
  · simp [sub_eq_add_neg]
  · simp

/-- The corresponding result on a ball. -/
theorem ball_rigidity {z : Plane → Plane} {a : Plane} {r : ℝ}
    (hr : 0 < r) (hz : ContDiffOn ℝ 2 z (Metric.ball a r))
    (hk : IsKillingOn z (Metric.ball a r)) :
    ∃ c : Plane, ∃ β : ℝ, ∀ x ∈ Metric.ball a r, z x = c + β • quarterTurn x :=
  planar_rigidity Metric.isOpen_ball (convex_ball a r).isPreconnected
    ⟨a, Metric.mem_ball_self hr⟩ hz hk

section TestFunctionDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compactly supported smooth scalar test functions with support contained
in `s`, represented as a submodule of Mathlib's actual Schwartz functions.
Every compactly supported `C∞` function has this representation by
`HasCompactSupport.toSchwartzMap`. -/
def localTests (s : Set E) : Submodule ℝ (SchwartzMap E ℝ) where
  carrier := {φ | HasCompactSupport φ ∧ tsupport φ ⊆ s}
  zero_mem' := by simp [HasCompactSupport, tsupport]
  add_mem' := by
    intro φ ψ hφ hψ
    exact ⟨hφ.1.add hψ.1, (tsupport_add φ ψ).trans (union_subset hφ.2 hψ.2)⟩
  smul_mem' := by
    intro a φ hφ
    refine ⟨?_, ?_⟩
    · exact hφ.1.smul_left (f := fun _ => a)
    · exact (tsupport_smul_subset_right (fun _ => a) φ).trans hφ.2

/-- Every ordinary compactly supported smooth function is an actual local
test; the Schwartz representation does not restrict the class of tests. -/
noncomputable def testOfSmoothCompact {s : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ s) : localTests s :=
  ⟨hc.toSchwartzMap hf, hc, hs⟩

/-- Smoothness on the open set is sufficient when the support lies inside
that set: outside the support the function is locally the constant zero.
This checks the usual zero-extension interpretation of local test functions. -/
theorem contDiff_of_contDiffOn_supported {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (hsupport : tsupport f ⊆ s) : ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ s
  · exact (hf x hx).contDiffAt (hs.mem_nhds hx)
  · have hnot : x ∉ tsupport f := fun h => hx (hsupport h)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hnot)

/-- Every function smooth on `s` with compact support contained in `s` is a
member of the actual local test space, after the standard zero extension. -/
noncomputable def testOfSmoothOnCompact {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (hc : HasCompactSupport f) (hsupport : tsupport f ⊆ s) : localTests s :=
  testOfSmoothCompact (contDiff_of_contDiffOn_supported hs hf hsupport) hc hsupport

@[simp] theorem testOfSmoothCompact_apply {s : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ s) (x : E) :
    ((testOfSmoothCompact hf hc hs : localTests s) : SchwartzMap E ℝ) x = f x := rfl

@[simp] theorem testOfSmoothOnCompact_apply {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (hc : HasCompactSupport f) (hsupport : tsupport f ⊆ s) (x : E) :
    ((testOfSmoothOnCompact hs hf hc hsupport : localTests s) : SchwartzMap E ℝ) x = f x := rfl

/-- Differentiation preserves the compact support and the containing open
set of a test function. No boundary extension or support assumption is hidden. -/
theorem test_derivative_mem {s : Set E} {φ : SchwartzMap E ℝ}
    (hφ : φ ∈ localTests s) (v : E) :
    LineDeriv.lineDerivOpCLM ℝ (SchwartzMap E ℝ) v φ ∈ localTests s := by
  refine ⟨hφ.1.fderiv_apply ℝ v, ?_⟩
  exact (SchwartzMap.tsupport_lineDerivOp_subset v φ).trans hφ.2

/-- The actual directional derivative on compactly supported test functions. -/
noncomputable def testDerivative (s : Set E) (v : E) :
    localTests s →ₗ[ℝ] localTests s :=
  (LineDeriv.lineDerivOpCLM ℝ (SchwartzMap E ℝ) v).toLinearMap.restrict
    (fun _ hφ => test_derivative_mem hφ v)

@[simp] theorem testDerivative_apply (s : Set E) (v : E)
    (φ : localTests s) (x : E) :
    ((testDerivative s v φ : localTests s) : SchwartzMap E ℝ) x =
      fderiv ℝ (φ : SchwartzMap E ℝ) x v := rfl

/-- Mixed directional derivatives commute on actual smooth test functions. -/
theorem schwartz_derivatives_commute (φ : SchwartzMap E ℝ) (u v : E) :
    LineDeriv.lineDerivOpCLM ℝ (SchwartzMap E ℝ) u (LineDeriv.lineDerivOpCLM ℝ (SchwartzMap E ℝ) v φ) =
      LineDeriv.lineDerivOpCLM ℝ (SchwartzMap E ℝ) v (LineDeriv.lineDerivOpCLM ℝ (SchwartzMap E ℝ) u φ) := by
  ext x
  change fderiv ℝ (fun y => fderiv ℝ φ y v) x u =
    fderiv ℝ (fun y => fderiv ℝ φ y u) x v
  have hφ : ContDiffAt ℝ 2 φ x := (φ.smooth 2).contDiffAt
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa [fderiv_clm_apply hDφ (differentiableAt_const u),
    fderiv_clm_apply hDφ (differentiableAt_const v)] using
    hφ.isSymmSndFDerivAt (by simp) u v

/-- The support-preserving derivatives commute as operators on local tests. -/
theorem test_derivatives_commute (s : Set E) (φ : localTests s) (u v : E) :
    testDerivative s u (testDerivative s v φ) =
      testDerivative s v (testDerivative s u φ) := by
  apply Subtype.ext
  exact schwartz_derivatives_commute (φ : SchwartzMap E ℝ) u v

/-- The algebraic dual of the actual local test-function space. Ordinary
distributions are linear functionals of this kind, with an additional
continuity condition. The identities below hold already for the larger
algebraic dual, so continuity is not needed or assumed for these identities. -/
abbrev TestFunctional (s : Set E) := localTests s →ₗ[ℝ] ℝ

/-- The genuine distributional directional derivative, defined by duality
against the negative derivative of each smooth compactly supported test. -/
noncomputable def distributionDerivative {s : Set E} (v : E)
    (T : TestFunctional s) : TestFunctional s :=
  -(T.comp (testDerivative s v))

@[simp] theorem distributionDerivative_apply {s : Set E} (v : E)
    (T : TestFunctional s) (φ : localTests s) :
    distributionDerivative v T φ = -T (testDerivative s v φ) := rfl

@[simp] theorem distributionDerivative_zero {s : Set E} (v : E) :
    distributionDerivative v (0 : TestFunctional s) = 0 := by
  ext φ
  simp

theorem distributionDerivative_add {s : Set E} (v : E)
    (S T : TestFunctional s) :
    distributionDerivative v (S + T) =
      distributionDerivative v S + distributionDerivative v T := by
  ext φ
  simp [add_comm]

theorem distributionDerivative_smul {s : Set E} (v : E)
    (a : ℝ) (T : TestFunctional s) :
    distributionDerivative v (a • T) = a • distributionDerivative v T := by
  ext φ
  simp

/-- Distributional derivatives commute because the actual test derivatives
commute; both negative signs cancel. -/
theorem distribution_derivatives_commute {s : Set E} (T : TestFunctional s) (u v : E) :
    distributionDerivative u (distributionDerivative v T) =
      distributionDerivative v (distributionDerivative u T) := by
  ext φ
  simp only [distributionDerivative_apply, neg_neg]
  rw [test_derivatives_commute]

/-- The symmetric distributional gradient of a family of component
functionals, with specified coordinate directions. -/
noncomputable def distributionStrain {ι : Type*} {s : Set E}
    (e : ι → E) (Z : ι → TestFunctional s) (i j : ι) : TestFunctional s :=
  (1 / 2 : ℝ) •
    (distributionDerivative (e i) (Z j) + distributionDerivative (e j) (Z i))

/-- The Hessian identity, proved for the genuine dual
derivatives of local test functions, in any dimension. -/
theorem distribution_hessian_identity {ι : Type*} {s : Set E}
    (e : ι → E) (Z : ι → TestFunctional s) (i j k : ι) :
    distributionDerivative (e i) (distributionDerivative (e j) (Z k)) =
      distributionDerivative (e i) (distributionStrain e Z j k) +
      distributionDerivative (e j) (distributionStrain e Z i k) -
      distributionDerivative (e k) (distributionStrain e Z i j) := by
  simp only [distributionStrain, distributionDerivative_smul, distributionDerivative_add]
  rw [distribution_derivatives_commute (Z k) (e j) (e i),
    distribution_derivatives_commute (Z j) (e k) (e i),
    distribution_derivatives_commute (Z i) (e k) (e j)]
  module

/-- Vanishing distributional symmetric gradient forces the actual second
distributional derivatives to vanish. `DistributionConnected` subsequently
proves the affine integral representation on connected open planar domains,
and `DistributionConnectedKilling` composes it with this identity. -/
theorem distribution_hessian_eq_zero {ι : Type*} {s : Set E}
    (e : ι → E) (Z : ι → TestFunctional s)
    (hstrain : ∀ i j, distributionStrain e Z i j = 0) (i j k : ι) :
    distributionDerivative (e i) (distributionDerivative (e j) (Z k)) = 0 := by
  rw [distribution_hessian_identity e Z i j k,
    hstrain j k, hstrain i k, hstrain i j]
  simp

end TestFunctionDual

end FlowAnalysis.KillingRigidity
