module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Smooth
public import Planar.Linearised.Torus.ReconstructionCorrection

/-! # The physical scalar Euler equation at every point

Evaluation is a bounded functional in H². Apply it to the H² derivative
and identify both differentiated terms in physical coordinates. The
pointwise representative is shared by the equation and (A.17).
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth)
open SobolevSmoothReconstruction (physicalRepresentative physicalRepresentative_contDiff
  physicalRepresentative_periodic physicalRepresentative_underlying)
open GlobalVectorCalculus (planarCurl)
open Planar.Extras.TorusCurl (K)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
variable {w : Scalar} {g : C(Time S,Scalar)}
local notation "I" => Time S
set_option maxHeartbeats 750000

private theorem read_eq {v : Space 2} {f : C(Torus,ℝ)}
    (h : scalar 2 v = f.toLp 2 haar ℝ) : readScalar v = f := by
  have he := readScalar_ae v
  rw [h] at he
  exact DFunLike.coe_injective (eq_of_haar (readScalar v).continuous f.continuous
    (he.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar f)))

private theorem coherent (u : ∀ m, Space m)
    (he : ∀ m, physical m (u m) = physical 0 (u 0)) :
    ∃ v : SmoothField, ∀ m, ofSmooth m v = u m := by
  let a := (u 0).val.val
  have hu (m : ℕ) : (u m).val.val = a := by
    rw [← physical_pullback,he,physical_pullback]
  have ha (m : ℕ) : TorusSobolev.HasOrder m a := by
    rw [← hu m]
    exact (u m).val.property
  have hr : TorusReal.IsReal a := RealSobolevReality.space_isReal 0 (u 0)
  let v : SmoothField := ⟨physicalRepresentative a ha,physicalRepresentative_contDiff a ha,
    physicalRepresentative_periodic a ha⟩
  refine ⟨v,fun m => ?_⟩
  apply RealSobolevScale.toL2_injective m
  rw [RealSobolevScale.toL2_apply,RealSobolevScale.toL2_apply,hu]
  exact physicalRepresentative_underlying a ha hr

theorem orbit_field (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) (r : ℝ) :
    ∃ v : SmoothField, ∀ m, ofSmooth m v = A.orbit hw hg s m r := by
  apply coherent
  intro m
  unfold orbit
  rw [← physical_lower 0 m (Nat.zero_le m),A.higher_lower 0 m (Nat.zero_le m)
    (hw.regular 0) (hg.hs A.flow.time 0)]

private def evaluation (x : Plane) : Space 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (toTorus x)).comp readScalar

theorem classical_derivative (hw : SmoothScalar w) (hg : SmoothSource g) (s : I)
    (f b : ℝ → C(Torus,ℝ)) (k : ℝ → C(Torus,Plane))
    (hf : ∀ t : I, (f t).toLp 2 haar ℝ = A.solution w g (s,t))
    (hb : ∀ t : I, (b t).toLp 2 haar ℝ = g t)
    (hk : ∀ t : I, ∀ i, ∀ᵐ q ∂haar, (K (encode ((f t).toLp 2 haar ℝ)) i q).re =
      component (k t q) i) (t : I) (x : Plane) :
    HasDerivWithinAt (fun r => scalarLift (f r) x)
      (scalarLift (b t) x - fderiv ℝ (planarCurl (lift (Y t))) x (lift (k t) x) -
         fderiv ℝ (scalarLift (f t)) x (lift (Y t) x)) (Icc 0 S) t := by
  let u := A.orbit hw hg s
  have he (r : I) : scalar 2 (u 2 r) = (f r).toLp 2 haar ℝ := by
    rw [hf,show u 2 r = A.orbit hw hg s 2 r from rfl,A.orbit_scalar,Kernel.clip_eq]
  have hs (r : I) : readScalar (u 2 r) = f r := read_eq (he r)
  have hb' : readScalar ((hg.hs A.flow.time 2).up t) = b t :=
    read_eq (((hg.hs A.flow.time 2).1 t).scalar_up.trans (hb t).symm)
  have hk' : ∀ i, ∀ᵐ q ∂haar, (K (encode (scalar 2 (u 2 t))) i q).re =
      component (k t q) i := by rw [he]; exact hk t
  have hn : evaluation x ((correction A.path 2).op t (u 2 t)) =
      fderiv ℝ (planarCurl (lift (Y t))) x (lift (k t) x) :=
    correction_lift A.path t _ _ hk' x
  have ha : evaluation x (A.advection 2 t (u 3 t)) =
      fderiv ℝ (scalarLift (f t)) x (lift (Y t) x) := by
    obtain ⟨v,hv⟩ := A.orbit_field hw hg s t
    have hv' : ∀ m, ofSmooth m v = u m t := hv
    rw [← hs t,← hv',← hv']
    exact A.advection_lift t v x
  have hd := (evaluation x).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
    (A.orbit_derivative hw hg s 2 t t.property)
  rw [Kernel.clip_eq,(evaluation x).map_sub,(evaluation x).map_sub] at hd
  have hsource : evaluation x ((hg.hs A.flow.time 2).up t) = scalarLift (b t) x :=
    congrArg (fun a => scalarLift a x) hb'
  rw [← hsource,← hn,← ha]
  refine hd.congr ?_ ?_
  · intro r hr
    exact congrArg (fun a => scalarLift a x) (hs ⟨r,hr⟩).symm
  · exact congrArg (fun a => scalarLift a x) (hs t).symm

/-- The inhomogeneous equation, including both endpoints and arbitrary
initial time. Neither the source nor the vorticity has to have mean zero. -/
theorem classical_solution (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) :
    ∃ (f b : ℝ → C(Torus,ℝ)) (k : ℝ → C(Torus,Plane)),
      (∀ t : I, (f t).toLp 2 haar ℝ = A.solution w g (s,t)) ∧
      (∀ t : I, (b t).toLp 2 haar ℝ = g t) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (b p.1) p.2) (Icc 0 S ×ˢ univ) ∧
      SmoothPath S k ∧
      (∀ t : I, ∀ i, ∀ᵐ q ∂haar, (K (encode ((f t).toLp 2 haar ℝ)) i q).re =
        component (k t q) i) ∧
      ∀ t : I, ∀ x, HasDerivWithinAt (fun r => scalarLift (f r) x)
        (scalarLift (b t) x - fderiv ℝ (planarCurl (lift (Y t))) x (lift (k t) x) -
          fderiv ℝ (scalarLift (f t)) x (lift (Y t) x)) (Icc 0 S) t := by
  obtain ⟨f,he,hf⟩ := A.solution_smooth hw hg s
  obtain ⟨k,hk,hr⟩ := velocity_smooth A.flow.time f hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨f,b,k,he,hb,hf,hb',hk,fun t => hr t t.property,
    A.classical_derivative hw ⟨b,hb,hb'⟩ s f b k he hb (fun t => hr t t.property)⟩

end Planar.Linearised.Periodic.Operators
