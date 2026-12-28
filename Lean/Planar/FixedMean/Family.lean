module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.MeanLaw
public import Planar.FixedMean.Restriction
public import Planar.ContinuousControls.Availability
public import Planar.Periodic.Flow

/-! # Availability for fixed data on the torus, pp. 23 and 59

Only the viscosity, terminal time, prescribed force and mean-free actuator
family enter the data. The initial velocity enters separately, through
its mean. The free endpoints and the force approximation used by the
return proof are obtained here from the physical hypotheses.
-/
@[expose] public noncomputable section
namespace Planar.FixedMean
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalObservations (strong realization)
open Families ForcedSpace
open ContinuousControls (Reach evolution)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {ν T : ℝ} {f : ℝ → L2}

structure Data (G : ι → C(Torus,Registry.Plane)) (ν T : ℝ) (f : ℝ → L2) : Prop where
  visc : 0 < ν
  time : 0 < T
  force : MemL2Hs 0 T f
  real : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)
  zero : ∀ i, mean (toL2 (G i)) = 0

variable (D : Data G ν T f) (x : L2)
  (K : Type) [MetricSpace K] [CompactSpace K]

def center : C(K,Phase) →L[ℝ] C(K,Phase) :=
  ContinuousLinearMap.compLeftContinuous ℝ K erase

def offsets (x : L2) (f : ℝ → L2) (K : Type) [MetricSpace K] (t : ℝ) : C(K,Phase) :=
  ContinuousMap.const K (meanPath x f t)

omit [CompactSpace K] in
theorem center_apply (u : C(K,Phase)) (p : K) : center K u p = erase (u p) := rfl

omit [CompactSpace K] in
theorem center_iff (u : C(K,Phase)) :
    center K u = u ↔ ∀ p, average (u p) = 0 :=
  ⟨fun h p => (erase_eq_self_iff _).mp (DFunLike.congr_fun h p),
   fun h => ContinuousMap.ext fun p => (erase_eq_self_iff _).mpr (h p)⟩

def Data.base : Evolution C(K,Phase) :=
  evolution K G 1 ν T f (Periodic.OrderOne.free_endpoint D.visc D.force D.real)

def Data.auxiliary (D : Data G ν T f) (x : L2) (K : Type) [MetricSpace K] [CompactSpace K] :
    Evolution C(K,Phase) := extended (D.base K) (center K) (offsets x f K)

theorem Data.frame : Frame (D.base K) (center K) (offsets x f K) := by
  refine ⟨fun h => h.1,(center K).continuous,?_,?_,?_,?_⟩
  · intro u
    exact ContinuousMap.ext fun p => erase_idem (u p)
  · have hc : Continuous (fun u : Phase => ContinuousMap.const K u) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact hc.comp_continuousOn (continuous_meanPath x D.time.le D.force)
  · intro u t
    ext1 p
    change erase (u p + meanPath x f t) = erase (u p)
    rw [map_add,erase_meanPath,add_zero]
  · intro a b u v ha hb h hu
    exact ContinuousMap.ext (preserve (x := x) D.force D.real D.zero ha hb
      (u := u) (v := v) h (fun p => DFunLike.congr_fun hu p))

theorem Data.exact_reach {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (u v : C(K,Phase))
    (hu : ∀ p, average (u p) = Approximation.Periodic.M x f a) :
    (D.auxiliary x K).reaches a b u v ↔ Reach G ν f a b
      (fun p => realization 1 (u p).val) (fun p => realization 1 (v p).val) :=
  (D.frame x K).reaches_iff ha hb (ContinuousMap.ext fun p =>
    (restore_iff x f a (u p)).mpr (hu p))

/-- Every ordinary free comparison, including its arbitrarily short
terminal truncations, remains available in the auxiliary evolution. -/
theorem Data.model (A : SmoothFreeEvolution.Data (ν/period^2)) :
    Model (D.auxiliary x K) (div_pos D.visc (sq_pos_of_pos period_pos)) A
      (ForceCost.Q 1 f (ForcedStability.forceCost 1 (ν/period^2))) := by
  have H := ContinuousControls.model (Periodic.OrderOne.free_endpoint D.visc D.force D.real)
    K (m := 1) le_rfl D.visc D.time (Periodic.order_one_approx D.force D.real) G A
  refine ⟨fun u => extend_relates _ _ _ (H.idle u),H.mono,H.cont,H.real,?_⟩
  intro M hM a Δ ha hΔ hb u
  obtain ⟨v,hv,h⟩ := H.free M hM a Δ ha hΔ hb u
  refine ⟨v,?_,h⟩
  intro η hη
  obtain ⟨t,ht,ht',w,hw,hw'⟩ := hv η hη
  exact ⟨t,ht,ht',w,.ordinary hw,hw'⟩

theorem Data.idle : ∀ u, (D.auxiliary x K).Relates u u :=
  (D.model x K (ConstructedSmoothEvolution.freeData _
    (div_pos D.visc (sq_pos_of_pos period_pos)))).idle

/-- The availability test for one prescribed increment family. This definition
uses only the controlled Navier–Stokes relation, including its common
support and time derivative conditions. -/
def Data.shift (D : Data G ν T f) (x : L2) {K : Type} [MetricSpace K] [CompactSpace K]
    (w : C(K,Phase)) : Prop := Test (D.base K) (center K) (offsets x f K) w

variable {K : Type} [MetricSpace K] [CompactSpace K]

theorem Data.shift_iff (w : C(K,Phase)) :
    D.shift x w ↔ ∀ u, (D.auxiliary x K).Relates u (u+w) :=
  (D.frame x K).test_iff w

/-- The explicit quantifiers over all shrinking intervals. The mean is
restored separately at both ends of each solution. -/
theorem Data.sequential_iff (z : C(K,Phase)) :
    D.shift x z ↔ ∀ u : C(K,Phase), (∀ p, average (u p) = 0) → ∀ a b : ℕ → ℝ,
      (∀ n, 0 ≤ a n ∧ b n ≤ T ∧ a n < b n) →
      Tendsto (fun n => b n - a n) atTop (𝓝 0) →
      ∀ v : ℕ → C(K,Phase), (∀ n p, average (v n p) = 0) → Tendsto v atTop (𝓝 u) →
      ∃ w : ℕ → C(K,Phase), (∀ n, (∀ p, average (w n p) = 0) ∧
        Reach G ν f (a n) (b n)
          (fun p => realization 1 (v n p + meanPath x f (a n)).val)
          (fun p => realization 1 (w n p + meanPath x f (b n)).val)) ∧
        Tendsto w atTop (𝓝 (u + z)) := by
  unfold Data.shift Test
  simp only [center_iff]
  rfl

end Planar.FixedMean
