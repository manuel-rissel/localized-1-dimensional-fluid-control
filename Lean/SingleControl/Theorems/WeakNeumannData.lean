module
public import SingleControl.PressurePotential
public import SingleControl.DriftCompareData
public import Boundary.ScalarSkew
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder

/-! # The weak normal trace and the normalized Neumann problem

A solenoidal velocity acts on scalar H¹ test functions by pairing with
their gradients. This functional vanishes on H¹₀ and on constants. The
Neumann solution below is defined for the full class of such functionals.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}

/-- Scalar Sobolev gradient in the coordinates of the physical velocity. -/
def grad (dom : Domain Ω Γ) : H¹(region Ω) →L[ℝ] H Ω :=
  (pull dom.isOpen).toContinuousLinearMap.comp wkpGradientCLM

/-- The normal trace by Green's formula for a divergence-free field. -/
def normal (dom : Domain Ω Γ) (u : H Ω) : H¹(region Ω) →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (grad dom)

/-- The trace acts only on boundary values and has zero total flux.
The space of Dirichlet gradients is the closure in L² of gradients of
smooth compactly supported tests, and includes the zero gradient. -/
def Balanced (dom : Domain Ω Γ) (Q : H¹(region Ω) →L[ℝ] ℝ) : Prop :=
  ∀ p, grad dom p ∈ gradientSpace Ω → Q p = 0

theorem normal_apply (dom : Domain Ω Γ) (u : H Ω) (p : H¹(region Ω)) :
    normal dom u p = ∫ x in region Ω, ⟪u (vectorEquiv.symm x), ∇ p x⟫_ℝ := by
  change ⟪u,pull dom.isOpen (∇ p)⟫_ℝ = _
  rw [L2.inner_def,← pull_inner dom.isOpen (∇ p) (fun x => u (vectorEquiv.symm x))]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem normal_balanced (dom : Domain Ω Γ) {u : H Ω} (hu : DriftCompare.Sol u) :
    Balanced dom (normal dom u) := by
  have h : gradientSpace Ω ≤ (innerSL ℝ u).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℝ u).isClosed_ker
    rintro _ ⟨q,rfl⟩
    obtain ⟨hq,hk,hs,_⟩ := representative_represents q
    exact (real_inner_comm _ _).trans (hu _ hq hk hs)
  exact fun _ hp => h hp

variable {Q : H¹(region Ω) →L[ℝ] ℝ} {p r : H¹(region Ω)}

theorem Balanced.constant (h : Balanced dom Q) (hp : ∇ p = 0) : Q p = 0 := by
  apply h
  change pull dom.isOpen (∇ p) ∈ gradientSpace Ω
  rw [hp,map_zero]
  exact (gradientSpace Ω).zero_mem

theorem Balanced.same_trace (h : Balanced dom Q)
    (he : grad dom p - grad dom r ∈ gradientSpace Ω) : Q p = Q r := by
  rw [← sub_eq_zero,← map_sub]
  exact h _ (by rwa [map_sub])

/-- The Neumann equation uses all H¹ tests, with zero spatial mean of
the potential. -/
structure Solves (dom : Domain Ω Γ) (Q : H¹(region Ω) →L[ℝ] ℝ)
    (p : H¹(region Ω)) : Prop where
  normalized : (∫ x in region Ω, wkpBaseCoordinateCLM p x) = 0
  green : ∀ z : H¹(region Ω), ⟪grad dom p, grad dom z⟫_ℝ = Q z

theorem Solves.unique (h : Solves dom Q p) (k : Solves dom Q r) : p = r := by
  have he : grad dom p = grad dom r := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,← map_sub (grad dom),h.green,k.green,sub_self]
  have hi : IsFiniteMeasure (domainMeasure 2 (region Ω)) :=
    isFiniteMeasure_restrict.mpr (region_bounded dom.bounded).measure_lt_top.ne
  apply sub_eq_zero.mp
  refine eq_zero_of_integral_eq_zero_of_gradient_eq_zero (region_open dom.isOpen)
    dom.region_simplyConnected.isPathConnected.isConnected _ ?_ ?_
  · rw [map_sub,wkpIntegralCLM_apply,wkpIntegralCLM_apply]
    exact sub_eq_zero.mpr (h.normalized.trans k.normalized.symm)
  rw [map_sub]
  exact sub_eq_zero.mpr ((pull dom.isOpen).injective he)

/-- The image of the full H¹ gradient is closed by the bounded
mean-zero inverse on the smooth domain. -/
private theorem closed_range {D : Set Vec}
    (P : Lp Vec 2 (domainMeasure 2 D) →L[ℝ] H¹(D)) (h : ∀ z, ∇ (P (∇ z)) = ∇ z) :
    IsClosed (Set.range (fun z : H¹(D) => ∇ z)) := by
  have he : Set.range (fun z : H¹(D) => ∇ z) = {u | ∇ (P u) = u} := by
    ext u
    exact ⟨by rintro ⟨z,rfl⟩; exact h z,fun hu => ⟨P u,hu⟩⟩
  rw [he]
  exact isClosed_eq (wkpGradientCLM.continuous.comp P.continuous) continuous_id

/-- Riesz representation on gradients solves the variational problem
for every balanced trace functional. -/
theorem neumann (h : Balanced dom Q) : ∃! p, Solves dom Q p := by
  obtain ⟨P,hP,hG⟩ := Pressure.inverse_on_region dom
  let G := (wkpGradientCLM : H¹(region Ω) →L[ℝ] Spatial.Field Ω).toLinearMap.range
  have hc : IsClosed (G : Set (Spatial.Field Ω)) := closed_range P hG
  let : CompleteSpace G := hc.completeSpace_coe
  let R := Q.comp (P.comp G.subtypeL)
  let v := (InnerProductSpace.toDual ℝ G).symm R
  have hv : ∇ (P v.val) = v.val := by
    obtain ⟨z,hz⟩ := v.property
    exact (congrArg (fun u => ∇ (P u)) hz.symm).trans ((hG z).trans hz)
  have he : Solves dom Q (P v.val) := by
    refine ⟨hP _,fun z => ?_⟩
    let w : G := ⟨∇ z,z,rfl⟩
    change ⟪pull dom.isOpen (∇ (P v.val)),pull dom.isOpen (∇ z)⟫_ℝ = _
    rw [hv,LinearIsometry.inner_map_map]
    have hq : Q (P (∇ z)) = Q z := by
      rw [← sub_eq_zero,← map_sub]
      exact h.constant (by rw [map_sub,hG,sub_self])
    exact (show ⟪v,w⟫_ℝ = R w from InnerProductSpace.toDual_symm_apply).trans hq
  exact ⟨_,he,fun _ h' => h'.unique he⟩

end SingleControl.Theorems.WeakNeumann
