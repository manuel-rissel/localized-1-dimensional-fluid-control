module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Motion
public import Planar.Linearised.Torus.Descent
public import FlowAnalysis.SobolevPullbackOperator

/-! # Uniform Sobolev transport by the auxiliary motion

Conjugate each area-preserving motion by the quotient change of period.
The spatial derivatives can be bounded using the smooth auxiliary times,
so joint strong continuity and the uniform bounds survive an arbitrary
continuous change of clock on the physical interval.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Auxiliary

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (SmoothField Space ofSmooth ofSmooth_dense)
open SobolevPullbackOperator
open PeriodGeometry (torusScale)
open scoped ContDiff

set_option maxHeartbeats 350000
variable (A : Auxiliary)

/-- A single family of physical quotient maps, also defined for
auxiliary time arguments outside the interval of the physical clock. -/
theorem quotient_exists :
    ∃ φ : C(ℝ × ℝ, C(Torus,Torus)),
      (∀ p x, φ p (toTorus x) = toTorus (A.B p.1 p.2 x)) ∧
      ∀ p, MeasurePreserving (φ p) haar haar := by
  obtain ⟨φ,hφ⟩ := descend_family (fun p : ℝ × ℝ => A.B p.1 p.2)
    A.smooth.continuous (fun p => A.equivariant p.1 p.2)
  refine ⟨φ,hφ,?_⟩
  rintro ⟨t,s⟩
  let f : Plane ≃ₜ Plane := {
    toFun := A.B t s
    invFun := A.B s t
    left_inv := fun x => (A.compose s t s x).trans (A.identity s x)
    right_inv := fun x => (A.compose t s t x).trans (A.identity t x)
    continuous_toFun := A.smooth.continuous.comp
      ((continuous_const (y := (t,s))).prodMk continuous_id)
    continuous_invFun := A.smooth.continuous.comp
      ((continuous_const (y := (s,t))).prodMk continuous_id) }
  exact area_under_quotient f (A.equivariant s t) (A.area t s) (φ (t,s)) (hφ (t,s))

def unitData (p : ℝ × ℝ) : SobolevWeightedPullback.Data where
  coefficient _ := ContinuousLinearMap.id ℝ Plane
  transport x := period⁻¹ • A.B p.1 p.2 (period • x)
  coefficient_smooth := contDiff_const
  transport_smooth := (contDiff_const (c := period⁻¹)).fun_smul (A.smooth.comp
    ((contDiff_const (c := p)).prodMk ((contDiff_const (c := period)).fun_smul contDiff_id)))
  coefficient_periodic _ _ := rfl
  transport_equivariant x k := by
    rw [smul_add,PeriodGeometry.smul_shift,A.equivariant,smul_add,
      PeriodGeometry.inv_smul_shift period_pos]
  quotient := ⟨(torusScale period_pos).symm ∘ (A.quotient_exists.choose p) ∘ torusScale period_pos,
    (torusScale period_pos).symm.continuous.comp
      ((A.quotient_exists.choose p).continuous.comp (torusScale period_pos).continuous)⟩
  quotient_lift x := by
    change LocalTorusForcing.toTorus _ =
      (torusScale period_pos).symm (A.quotient_exists.choose p
        (torusScale period_pos (LocalTorusForcing.toTorus x)))
    rw [PeriodGeometry.torusScale_toTorus]
    change _ = (torusScale period_pos).symm (A.quotient_exists.choose p (toTorus (period • x)))
    rw [A.quotient_exists.choose_spec.1]
    exact (PeriodGeometry.torusScale_symm_toTorus period_pos _).symm
  preserves_volume := (PeriodL2.inverse_measurePreserving period_pos).comp
    ((A.quotient_exists.choose_spec.2 p).comp (PeriodFourier.torusScale_measurePreserving period_pos))

theorem unit_smooth :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => (A.unitData p.1).transport p.2) :=
  (contDiff_const (c := period⁻¹)).fun_smul (A.smooth.comp (contDiff_fst.prodMk ((contDiff_const (c := period)).fun_smul contDiff_snd)))

variable {S : ℝ} (hS : 0 ≤ S) (χ : C(Time S, ℝ)) (m : ℕ)
local notation "I" => Time S

theorem uniform_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : I, ‖operator (A.unitData (χ s, χ t)) m‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := exists_uniform_opNorm_bound A.unitData contDiff_const A.unit_smooth
    (range χ ×ˢ range χ) ((isCompact_range χ.continuous).prod (isCompact_range χ.continuous)) m
  exact ⟨C,hC,fun t s => hb _ ⟨mem_range_self s,mem_range_self t⟩⟩

/-- The order-m pullback. The second time is the time of the datum. -/
def spatial : Kernel S (Space m) where
  time := hS
  op t s := operator (A.unitData (χ s,χ t)) m
  bound := (A.uniform_bound χ m).choose
  nonneg := (A.uniform_bound χ m).choose_spec.1
  estimate := (A.uniform_bound χ m).choose_spec.2
  strong := StrongLinearEvolution.continuous_uncurry
    (fun p : I × I => operator (A.unitData (χ p.2,χ p.1)) m)
    (fun v => (SobolevPullbackOperator.continuous_apply A.unitData contDiff_const A.unit_smooth
      m v).comp ((χ.continuous.comp continuous_snd).prodMk (χ.continuous.comp continuous_fst)))
    _ (fun p => (A.uniform_bound χ m).choose_spec.2 p.1 p.2)

/-- On the dense smooth domain the operator is actual scalar composition
in each component. No amplitude factor is applied to the scalar. -/
theorem spatial_smooth (t s : I) (v : SmoothField) :
    ∃ u : SmoothField, (A.spatial hS χ m).op t s (ofSmooth m v) = ofSmooth m u ∧
      ∀ x : Plane, (u : Plane → Plane) x =
        (v : Plane → Plane) (period⁻¹ • A.B (χ s) (χ t) (period • x)) :=
  ⟨_,operator_ofSmooth (A.unitData (χ s,χ t)) m v,fun _ => rfl⟩

/-- Both time orders and the inverse law follow from the planar
identities. Density passes the identities to all Sobolev data. -/
theorem spatial_laws : (A.spatial hS χ m).Transport := by
  let T := A.spatial hS χ m
  constructor
  · intro t x
    refine congrFun ((ofSmooth_dense m).equalizer (T.op t t).continuous continuous_id ?_) x
    funext v
    obtain ⟨u,hu,he⟩ := A.spatial_smooth hS χ m t t v
    have huv : u = v := by
      apply Subtype.ext
      funext y
      rw [he,A.identity,inv_smul_smul₀ period_pos.ne']
    exact hu.trans (congrArg (ofSmooth m) huv)
  · intro t r s x
    refine congrFun ((ofSmooth_dense m).equalizer
      ((T.op t r).continuous.comp (T.op r s).continuous) (T.op t s).continuous ?_) x
    funext v
    obtain ⟨u,hu,hu'⟩ := A.spatial_smooth hS χ m r s v
    obtain ⟨w,hw,hw'⟩ := A.spatial_smooth hS χ m t r u
    obtain ⟨z,hz,hz'⟩ := A.spatial_smooth hS χ m t s v
    have hwz : w = z := by
      apply Subtype.ext
      funext y
      rw [hw',hu',hz',smul_inv_smul₀ period_pos.ne',A.compose]
    exact (congrArg (T.op t r) hu).trans (hw.trans
      ((congrArg (ofSmooth m) hwz).trans hz.symm))

end Planar.Linearised.Periodic.Auxiliary
