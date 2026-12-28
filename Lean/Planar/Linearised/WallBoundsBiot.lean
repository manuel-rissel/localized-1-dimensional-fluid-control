module

public import Planar.Linearised.WallBoundsComparison
public import Planar.Linearised.WallBoundsPoisson
public import Boundary.SmoothBackground

/-! # The wall inverse curl on the completion of smooth restrictions

For smooth scalar data the velocity has a smooth extension to the
plane. Applying the graph bound to its two components gives a bound in
the derivative norm. The commutative diagram in L² then passes to the
completion by density.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 650000

theorem smooth_biot_bound {m n : ℕ} (hn : n ≤ m + 1) (i : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Smooth, ∃ u : Smooth,
      ‖jet dom n u‖ ≤ C * ‖jet dom m v‖ ∧
      scalar dom n (ofSmooth dom n u) =
        component Ω i (curlVelocity dom (scalar dom m (ofSmooth dom m v))) := by
  obtain ⟨R,hR⟩ := graph_biot dom hn i
  obtain ⟨A,hA,ha⟩ := graph_le dom m
  obtain ⟨D,hD,hd⟩ := jet_le dom n
  refine ⟨D * (‖R‖ * A),by positivity,?_⟩
  intro v
  obtain ⟨U,hU⟩ := graph_exists dom m v
  have he : base dom m U = scalar dom m (ofSmooth dom m v) :=
    Lp.ext (((matches_iff dom v U).mp hU).trans (scalar_ae dom m v).symm)
  obtain ⟨V,hV,hv⟩ := dom.smooth_reconstruction (smooth v) (scalar_ae dom m v)
  let u : Smooth := ⟨fun x => V x i, by
    change ContDiff ℝ ∞ (fun x => V x i)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV⟩
  let z := scalar dom m (ofSmooth dom m v)
  have hx : ⇑(component Ω i (curlVelocity dom z)) =ᵐ[μΩ] u.val := by
    filter_upwards [hv,component_ae Ω i (curlVelocity dom z)] with x h₁ h₂
    exact h₂.trans (congrArg (fun a : Vec => a i) h₁)
  have hu : Matches u (R U) := by
    rw [matches_iff dom,hR,he]
    exact hx
  refine ⟨u,(hd u (R U) hu).trans ?_,Lp.ext ((scalar_ae dom n u).trans hx.symm)⟩
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((R.le_opNorm U).trans (mul_le_mul_of_nonneg_left (ha v U hU) (norm_nonneg R))) hD

/-- A bounded lift on a dense subspace extends, preserving its
physical formula. The lift on the dense subspace is linear by
injectivity of the target realization. -/
theorem extend_lift {D E F G : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : D →ₗᵢ[ℝ] E) (he : DenseRange e)
    (T : E →L[ℝ] G) (j : F →L[ℝ] G) (hj : Function.Injective j)
    {C : ℝ} (h : ∀ x : D, ∃ y : F, ‖y‖ ≤ C * ‖x‖ ∧ j y = T (e x)) :
    ∃ R : E →L[ℝ] F, ∀ x, j (R x) = T x := by
  choose f hb hf using h
  let L : D →ₗ[ℝ] F := {
    toFun := f
    map_add' := fun x y => hj (by simp only [hf, map_add])
    map_smul' := fun c x => hj (by simp only [RingHom.id_apply, hf, map_smul]) }
  let A := L.mkContinuous C hb
  let R := A.extend e.toContinuousLinearMap
  refine ⟨R,?_⟩
  intro x
  refine he.induction_on x (isClosed_eq (j.continuous.comp R.continuous) T.continuous) ?_
  intro u
  change j (R (e u)) = T (e u)
  have hu : R (e u) = A u :=
    A.extend_eq (e := e.toContinuousLinearMap) he e.isometry.isUniformInducing u
  rw [hu]
  exact hf u

theorem biot_orders {m n : ℕ} (hn : n ≤ m + 1) (i : Fin 2) :
    ∃ L : State dom m →L[ℝ] State dom n, ∀ w,
      scalar dom n (L w) = component Ω i (curlVelocity dom (scalar dom m w)) := by
  obtain ⟨C,_,h⟩ := smooth_biot_bound dom hn i
  refine extend_lift (inclusion dom m) (inclusion_dense dom m)
    (((component Ω i).comp (curlVelocity dom)).comp (scalar dom m))
    (scalar dom n) (scalar_injective dom n) (C := C) ?_
  rintro ⟨_,v,rfl⟩
  obtain ⟨u,hb,he⟩ := h v
  exact ⟨ofSmooth dom n u,hb,he⟩

theorem biot (m : ℕ) (i : Fin 2) :
    ∃ L : State dom m →L[ℝ] State dom m, ∀ w,
      scalar dom m (L w) = component Ω i (curlVelocity dom (scalar dom m w)) :=
  biot_orders dom (Nat.le_succ m) i

theorem biot_gain (m : ℕ) (i : Fin 2) :
    ∃ L : State dom m →L[ℝ] State dom (m+1), ∀ w,
      scalar dom (m+1) (L w) = component Ω i (curlVelocity dom (scalar dom m w)) :=
  biot_orders dom le_rfl i

end Planar.Linearised.Wall.Sobolev
