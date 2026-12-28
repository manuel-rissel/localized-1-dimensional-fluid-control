module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.TransportDerivative
public import Planar.Linearised.Torus.TransportDerivativeField

/-! # The transport derivative on the smooth dense domain

In auxiliary time the orbit is a smooth periodic family in space.
We differentiate that family in its Hᵐ norm. Its derivative in the
open half-period is determined by the physical trajectory ODE. Integrating
then removes the change of time, including at the end points.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set Filter MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth periodic ambient)
open SobolevPullbackOperator (operator smoothOperator operator_ofSmooth)
open FlowSobolevGenerator (smoothGenerator generator_ofSmooth)
open CoreTransportSobolev (planarSobolev planarSobolev_congr planarSobolev_smul)
open GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative slice_contDiff)
open scoped ContDiff Topology

variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
local notation "U" => A.aux.spatial A.flow.time (clock S)
set_option maxHeartbeats 350000

private theorem scaled_particle (b : I) (hS : 0 < S) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (x : Plane) :
    HasDerivAt (fun u => A.aux.B u (clock S b) x)
      (deriv (Clock.σ S) r • lift (Y (Clock.σ S r)) (A.aux.B r (clock S b) x)) r := by
  let t : I := ⟨Clock.σ S r, Clock.mem hS.le r⟩
  have h := (A.trajectory t b x).scomp_hasDerivAt r
    (((Clock.smooth S).differentiable (by simp) r).hasDerivAt) (Clock.mem hS.le)
  rw [show clock S t = r from Clock.left_inv hS (Ioo_subset_Icc_self hr)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
  simp only [Function.comp_apply, Clock.left_inv hS (Ioo_subset_Icc_self hu)]

private theorem unit_particle (b : I) (hS : 0 < S) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (x : Plane) :
    HasDerivAt (fun u => (A.aux.unitData (u,clock S b)).transport x)
      (deriv (Clock.σ S) r • (A.reference ⟨_, Clock.mem hS.le r⟩).value
        ((A.aux.unitData (r,clock S b)).transport x)) r := by
  have h := (A.scaled_particle b hS hr (period • x)).const_smul (period⁻¹)
  change HasDerivAt _ (deriv (Clock.σ S) r • period⁻¹ • lift (Y (Clock.σ S r))
    (period • period⁻¹ • A.aux.B r (clock S b) (period • x))) r
  rw [smul_inv_smul₀ period_pos.ne', smul_comm]
  exact h

private def orbit (m : ℕ) (b : I) (v : SmoothField) (r : ℝ) : Space m :=
  operator (A.aux.unitData (r,clock S b)) m (ofSmooth m v)

private theorem scaled_orbit (m : ℕ) (b : I) (v : SmoothField)
    (hS : 0 < S) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    HasDerivAt (A.orbit m b v)
      (deriv (Clock.σ S) r • operator (A.aux.unitData (r,clock S b)) m
        (A.advection m ⟨_, Clock.mem hS.le r⟩ (ofSmooth (m+1) v))) r := by
  let t : I := ⟨Clock.σ S r, Clock.mem hS.le r⟩
  let d := fun u => A.aux.unitData (u,clock S b)
  let F := fun u => (smoothOperator (d u) v : Plane → Plane)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    (smooth v).comp (A.aux.unit_smooth.comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
  have hp := fun u => periodic (smoothOperator (d u) v)
  have hd : timeDerivative F r = (fun x => deriv (Clock.σ S) r •
      (smoothOperator (d r) (smoothGenerator (A.reference t) v) : Plane → Plane) x) := by
    funext x
    have ha := ((smooth v).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (A.unit_particle b hS hr x)
    rw [map_smul] at ha
    exact (hasDerivAt_timeDerivative F hF r x).unique ha
  apply FlowSobolevGenerator.hasDerivAt_of_ambient
  have hi : (fun u => ambient m (A.orbit m b v u)) =
      fun u => planarSobolev m (F u) (slice_contDiff F hF u) (hp u) := by
    funext u
    rw [orbit,operator_ofSmooth]
    rfl
  rw [hi, advection, generator_ofSmooth, operator_ofSmooth, map_smul,
    RealSmoothSobolev.ambient_ofSmooth, RealSmoothSobolev.realize_apply, ← planarSobolev_smul]
  convert SmoothSobolevFamily.hasDerivAt_planarSobolev m F hF hp r using 1
  exact planarSobolev_congr m _ _ _ _ _ _ hd.symm

private theorem orbit_integral (m : ℕ) (b t : I) (v : SmoothField)
    (K : Kernel S (Space m))
    (hup : ∀ a w, K.op b a w = operator (A.aux.unitData (clock S a, clock S b)) m w) :
    K.op b t (ofSmooth m v) =
      K.op b (K.clip 0) (ofSmooth m v) +
      ∫ r in (0:ℝ)..(t:ℝ), K.op b (K.clip r)
        (A.advection m (K.clip r) (ofSmooth (m+1) v)) := by
  let d := fun r => K.op b (K.clip r)
    (A.advection m (K.clip r) (ofSmooth (m+1) v))
  have hd : Continuous d := K.strong.comp
    ((continuous_const.prodMk K.clip_continuous).prodMk
      ((A.advection_strong m).comp (K.clip_continuous.prodMk continuous_const)))
  have hz : Continuous (A.orbit m b v) :=
    (SobolevPullbackOperator.continuous_apply A.aux.unitData contDiff_const
      A.aux.unit_smooth m (ofSmooth m v)).comp (continuous_id.prodMk (continuous_const (y := clock S b)))
  have he (hS : 0 < S) (r : ℝ) (hr : r ∈ Ioo 0 Real.pi) :
      HasDerivAt (A.orbit m b v) (deriv (Clock.σ S) r • d (Clock.σ S r)) r := by
    have hc : K.clip (Clock.σ S r) = ⟨_, Clock.mem hS.le r⟩ :=
      projIcc_of_mem K.time (Clock.mem hS.le r)
    have hclock : clock S ⟨_, Clock.mem hS.le r⟩ = r := Clock.left_inv hS (Ioo_subset_Icc_self hr)
    unfold d
    rw [hc, hup, hclock]
    exact A.scaled_orbit m b v hS hr
  have hi := Clock.primitive hz hd he t
  have hc : clock S (K.clip 0) = Clock.inv S 0 := congrArg (Clock.inv S)
    (congrArg Subtype.val (projIcc_of_mem K.time (left_mem_Icc.mpr K.time)))
  rw [hup t, hup (K.clip 0), hc]
  exact hi

theorem forward_smooth_integral (m : ℕ) (b t : I) (v : SmoothField) :
    (U m).op b t (ofSmooth m v) =
      (U m).op b ((U m).clip 0) (ofSmooth m v) +
      ∫ r in (0:ℝ)..(t:ℝ), (U m).op b ((U m).clip r)
        (A.advection m ((U m).clip r) (ofSmooth (m+1) v)) :=
  A.orbit_integral m b t v (U m) (fun _ _ => rfl)

end Planar.Linearised.Periodic.Operators
