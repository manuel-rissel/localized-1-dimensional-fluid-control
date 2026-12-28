module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallProjection
public import Planar.Linearised.WallBoundsEmbed
public import Planar.Linearised.WallDerivativeSpace

/-! # Vector Sobolev states on the fluid region

A state consists of the two scalar Sobolev components. Its realization
is the actual Euclidean-vector L² class. At order zero the scalar
realization is an isometry onto L², by density of interior tests.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Quadratic

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.DifferentiatedPullback (jetEnergy)
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

abbrev Pair (dom : Domain Ω Γ) (m : ℕ) := State dom m × State dom m

theorem scalar_norm_zero (x : State dom 0) : ‖scalar dom 0 x‖ = ‖x‖ := by
  refine (dense dom 0).induction_on x
    (isClosed_eq (scalar dom 0).continuous.norm continuous_norm) ?_
  intro u
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Lp.norm_sq_eq_integral_norm_sq, ofSmooth_norm, jet_norm_sq, jetEnergy,
    Finset.sum_range_one]
  apply integral_congr_ae
  filter_upwards [scalar_ae dom 0 u] with x hx
  rw [hx, norm_iteratedFDeriv_zero]

theorem scalar_surjective_zero : Function.Surjective (scalar dom 0) := by
  have hc : IsClosed (range (scalar dom 0)) := by
    have ha := (scalar dom 0).antilipschitz_of_bound (K := 1)
      (fun x => by simp [scalar_norm_zero])
    exact (ha.isClosedEmbedding (scalar dom 0).uniformContinuous).isClosed_range
  intro w
  apply hc.closure_subset
  refine closure_mono ?_ (testSpace_dense dom.isOpen w)
  rintro _ ⟨q,rfl⟩
  let f : Smooth := ⟨representative Ω q,(representative_represents q).1⟩
  exact ⟨ofSmooth dom 0 f, Lp.ext ((scalar_ae dom 0 f).trans (representative_represents q).2.2.2)⟩

def scalarEquiv : State dom 0 ≃L[ℝ] Scalar Ω :=
  ContinuousLinearEquiv.ofBijective (scalar dom 0)
    (LinearMap.ker_eq_bot.mpr (scalar_injective dom 0))
    (LinearMap.range_eq_top.mpr (scalar_surjective_zero dom))

def firstAxis : ℝ →L[ℝ] Vec :=
  vectorEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)

def secondAxis : ℝ →L[ℝ] Vec :=
  vectorEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)

def realize (m : ℕ) : Pair dom m →L[ℝ] H Ω :=
  ((firstAxis.compLpL 2 μΩ).comp (scalar dom m)).coprod
    ((secondAxis.compLpL 2 μΩ).comp (scalar dom m))

theorem realize_ae (m : ℕ) (p : Pair dom m) :
    ∀ᵐ x ∂μΩ, realize dom m p x =
      WithLp.toLp 2 ![scalar dom m p.1 x, scalar dom m p.2 x] := by
  let a := scalar dom m p.1
  let b := scalar dom m p.2
  change ∀ᵐ x ∂μΩ, (firstAxis.compLpL 2 μΩ a + secondAxis.compLpL 2 μΩ b : H Ω) x = _
  filter_upwards [Lp.coeFn_add (firstAxis.compLpL 2 μΩ a) (secondAxis.compLpL 2 μΩ b),
    firstAxis.coeFn_compLpL a, secondAxis.coeFn_compLpL b] with x hx ha hb
  rw [hx,Pi.add_apply,ha,hb]
  change vectorEquiv (a x,0) + vectorEquiv (0,b x) = WithLp.toLp 2 ![a x, b x]
  rw [← map_add]
  ext i
  fin_cases i <;> simp [vectorEquiv_apply,vector]

theorem realize_fst (m : ℕ) (p : Pair dom m) :
    component Ω 0 (realize dom m p) = scalar dom m p.1 := by
  apply Lp.ext
  filter_upwards [component_ae Ω 0 (realize dom m p),realize_ae dom m p] with x hx hp
  rw [hx,hp]
  rfl

theorem realize_snd (m : ℕ) (p : Pair dom m) :
    component Ω 1 (realize dom m p) = scalar dom m p.2 := by
  apply Lp.ext
  filter_upwards [component_ae Ω 1 (realize dom m p),realize_ae dom m p] with x hx hp
  rw [hx,hp]
  rfl

theorem realize_injective (m : ℕ) : Function.Injective (realize dom m) := by
  intro p q h
  exact Prod.ext
    (scalar_injective dom m (by rw [← realize_fst,← realize_fst,h]))
    (scalar_injective dom m (by rw [← realize_snd,← realize_snd,h]))

theorem realize_eq (m : ℕ) (p : Pair dom m) (F : H Ω)
    (h₀ : scalar dom m p.1 = component Ω 0 F)
    (h₁ : scalar dom m p.2 = component Ω 1 F) : realize dom m p = F := by
  apply Lp.ext
  filter_upwards [realize_ae dom m p, component_ae Ω 0 F, component_ae Ω 1 F] with x hx ha hb
  rw [hx,h₀,h₁,ha,hb]
  ext i
  fin_cases i <;> rfl

def atZero : H Ω →L[ℝ] Pair dom 0 :=
  let inv := (scalarEquiv dom).symm.toContinuousLinearMap
  (inv.comp (component Ω 0)).prod (inv.comp (component Ω 1))

theorem realize_atZero (F : H Ω) : realize dom 0 (atZero dom F) = F :=
  realize_eq dom 0 _ F ((scalarEquiv dom).apply_symm_apply (component Ω 0 F))
    ((scalarEquiv dom).apply_symm_apply (component Ω 1 F))

def jets (m : ℕ) {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) : Pair dom m :=
  (ofSmooth dom m ⟨fun x => (u x).1,hu.fst⟩,ofSmooth dom m ⟨fun x => (u x).2,hu.snd⟩)

theorem jets_ae (m : ℕ) {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) :
    ∀ᵐ x ∂μΩ, realize dom m (jets dom m hu) x = WithLp.toLp 2 ![(u x).1,(u x).2] := by
  filter_upwards [realize_ae dom m (jets dom m hu),
    scalar_ae dom m ⟨fun x => (u x).1,hu.fst⟩,
    scalar_ae dom m ⟨fun x => (u x).2,hu.snd⟩] with x he ha hb
  rw [he,jets,ha,hb]

theorem jets_dense (m : ℕ) :
    DenseRange (fun u : {f : Plane → Plane // ContDiff ℝ ∞ f} => jets dom m u.property) := by
  apply ((dense dom m).prodMap (dense dom m)).mono
  rintro _ ⟨⟨f,g⟩,rfl⟩
  exact ⟨⟨fun x => (f.val x,g.val x),(smooth f).prodMk (smooth g)⟩,rfl⟩

end Planar.Linearised.Wall.Quadratic
