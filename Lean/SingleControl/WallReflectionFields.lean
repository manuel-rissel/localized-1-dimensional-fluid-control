module
public import SingleControl.WallReflectionCalculus
public import SingleControl.MotionUnique

/-!
# Reflection of velocity, vorticity and directional derivatives

The operators act directly on L² equivalence classes. Both the direction
index and the vector index of the velocity jet are transformed.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}

namespace Mirror
variable (S : Mirror)


theorem test_smooth {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (S.reflectTest f) :=
  S.L.toContinuousLinearEquiv.contDiff.comp (hf.comp S.act_regular)

theorem test_compact {f : Plane → Vec} (hk : HasCompactSupport f) :
    HasCompactSupport (S.reflectTest f) :=
  (hk.comp_homeomorph S.spatialMap).comp_left (map_zero S.L)

theorem test_support (h : MapsTo S.act Ω Ω) {f : Plane → Vec} (hs : tsupport f ⊆ Ω) :
    tsupport (S.reflectTest f) ⊆ Ω := by
  refine (tsupport_comp_subset (map_zero S.L) (f ∘ S.act)).trans ?_
  intro x hx
  exact S.act_twice x ▸ h (hs (pull_support S.act_regular.continuous hx))

theorem test_twice (f : Plane → Vec) : S.reflectTest (S.reflectTest f) = f := by
  funext x
  simp only [reflectTest,S.act_twice,S.invol _]

theorem test_reverse_deriv {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (x : Plane) (i : Fin 2) :
    S.L (fderiv ℝ f (S.act x) (axis i)) =
      S.mix i (fderiv ℝ (S.reflectTest f) x (axis 0))
        (fderiv ℝ (S.reflectTest f) x (axis 1)) := by
  have h := S.test_deriv (S.test_smooth hf) (S.act x) i
  rw [S.test_twice,S.act_twice] at h
  rw [h,S.invol]

theorem scalar_reverse_deriv {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) (i : Fin 2) :
    fderiv ℝ f (S.act x) (axis i) =
      S.mix i (fderiv ℝ (f ∘ S.act) x (axis 0))
        (fderiv ℝ (f ∘ S.act) x (axis 1)) := by
  have h := S.pull_deriv (hf.comp S.act_regular) (S.act x) i
  have he : (f ∘ S.act) ∘ S.act = f := by funext x; simp [S.act_twice]
  rwa [he,S.act_twice] at h

variable (hm : MeasurePreserving S.act (volume.restrict Ω) (volume.restrict Ω))


def velocity : H Ω →L[ℝ] H Ω :=
  (S.L.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (volume.restrict Ω)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ S.act hm).toContinuousLinearMap

def scalar : Scalar Ω →L[ℝ] Scalar Ω :=
  -(Lp.compMeasurePreservingₗᵢ ℝ S.act hm).toContinuousLinearMap

theorem velocity_ae (u : H Ω) :
    ∀ᵐ x ∂volume.restrict Ω, S.velocity hm u x = S.L (u (S.act x)) := by
  let v := Lp.compMeasurePreserving S.act hm u
  filter_upwards [S.L.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL v,
    Lp.coeFn_compMeasurePreserving u hm] with x hx hu
  exact hx.trans (congrArg S.L hu)

theorem scalar_ae (w : Scalar Ω) :
    ∀ᵐ x ∂volume.restrict Ω, S.scalar hm w x = -w (S.act x) := by
  filter_upwards [Lp.coeFn_neg (Lp.compMeasurePreserving S.act hm w),
    Lp.coeFn_compMeasurePreserving w hm] with x hx hw
  exact hx.trans (congrArg Neg.neg hw)

theorem velocity_inner (u v : H Ω) : ⟪S.velocity hm u,S.velocity hm v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def,← hm.integral_comp S.spatialMap.measurableEmbedding
    (fun x => ⟪u x,v x⟫_ℝ)]
  apply integral_congr_ae
  filter_upwards [S.velocity_ae hm u,S.velocity_ae hm v] with x hx hy
  rw [hx,hy,S.L.inner_map_map]

theorem velocity_twice (u : H Ω) : S.velocity hm (S.velocity hm u) = u := by
  apply Lp.ext
  filter_upwards [S.velocity_ae hm (S.velocity hm u),hm.quasiMeasurePreserving.ae (S.velocity_ae hm u)]
    with x hx hy
  rw [hx,hy,S.invol,S.act_twice]

theorem velocity_symmetric (u v : H Ω) : ⟪u,S.velocity hm v⟫_ℝ = ⟪S.velocity hm u,v⟫_ℝ := by
  simpa only [S.velocity_twice hm] using (S.velocity_inner hm u (S.velocity hm v)).symm

def jet : Jet Ω →L[ℝ] Jet Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => H Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases ((S.velocity hm).comp (Spatial.coord Ω 0))
      (fun i => S.mix i ((S.velocity hm).comp (Spatial.coord Ω 1))
        ((S.velocity hm).comp (Spatial.coord Ω 2)))))

theorem jet_zero (u : Jet Ω) : S.jet hm u 0 = S.velocity hm (u 0) := rfl

theorem jet_succ (u : Jet Ω) (i : Fin 2) :
    S.jet hm u i.succ = S.mix i (S.velocity hm (u 1)) (S.velocity hm (u 2)) := by
  fin_cases i <;> rfl

theorem mix_ae (i : Fin 2) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : Lp E 2 (volume.restrict Ω)) :
    ∀ᵐ z ∂volume.restrict Ω, S.mix i x y z = S.mix i (x z) (y z) := by
  let a := S.L (unit i) 0
  let b := S.L (unit i) 1
  filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y]
    with z hz hx hy
  change (a • x + b • y) z = _
  rw [hz,Pi.add_apply,hx,hy]
  rfl

theorem jet_ae (u : Jet Ω) (i : Fin 2) :
    ∀ᵐ x ∂volume.restrict Ω, S.jet hm u i.succ x =
      S.L (S.mix i (u 1 (S.act x)) (u 2 (S.act x))) := by
  rw [S.jet_succ]
  filter_upwards [S.mix_ae i (S.velocity hm (u 1)) (S.velocity hm (u 2)),
    S.velocity_ae hm (u 1),S.velocity_ae hm (u 2)] with x hx h₁ h₂
  rw [hx,h₁,h₂,mix,mix,map_add,map_smul,map_smul]

def gradientPull (D : Fin 2 → Scalar Ω) (i : Fin 2) : Scalar Ω :=
  S.mix i (S.scalar hm (D 0)) (S.scalar hm (D 1))

theorem gradientPull_ae (D : Fin 2 → Scalar Ω) (i : Fin 2) :
    ∀ᵐ x ∂volume.restrict Ω, S.gradientPull hm D i x =
      -S.mix i (D 0 (S.act x)) (D 1 (S.act x)) := by
  unfold gradientPull
  filter_upwards [S.mix_ae i (S.scalar hm (D 0)) (S.scalar hm (D 1)),
    S.scalar_ae hm (D 0),S.scalar_ae hm (D 1)] with x hx h₁ h₂
  rw [hx,h₁,h₂,mix,mix,smul_neg,smul_neg,neg_add]

theorem gradientPull_energy {D : Fin 2 → ℝ → Scalar Ω} {μ : Measure ℝ}
    (hD : ∀ i, MemLp (D i) 2 μ) (i : Fin 2) :
    MemLp (fun t => S.gradientPull hm (fun j => D j t) i) 2 μ :=
  (((hD 0).continuousLinearMap_comp (S.scalar hm)).const_smul (S.L (unit i) 0)).add
    (((hD 1).continuousLinearMap_comp (S.scalar hm)).const_smul (S.L (unit i) 1))


end Mirror
end SingleControl.Reflection
