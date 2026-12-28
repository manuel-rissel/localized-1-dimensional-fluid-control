module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Flow
public import Planar.Periodic.Jump
public import Planar.Periodic.SmoothTargets

public import Planar.FiniteControls.Model
public import Planar.FiniteControls.Energy

/-!
# Finite families, the terminal jump and exact observations

Adapted from Planar.Periodic.Family and ControlFoundations.ForcedTerminal
(Apache-2.0). We make a jump in the closed order-m phase. Its continuous
inclusion into the prescribed order r also handles r = 0 directly.
-/

@[expose] public section
noncomputable section
namespace Planar.FiniteControls

open Set MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open Planar.Periodic (V)
open ControlFoundations.ForcedEvolution (phase solution_restrict)
open ControlFoundations.ForcedReach (FreeEndpoint)
open ControlFoundations.ForcedTerminal (observePhase forget_phase difference_mem)
open ControlFoundations.PhysicalObservations (realization strong)
open ControlFoundations.SobolevObservations (H forget variations inclusion inclusion_dense)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {ι : Type} [Fintype ι]
  {G : ι → C(Torus, Registry.Plane)} {m r : ℕ}


def Hits {r k : ℕ} (G : ι → C(Torus, Registry.Plane)) (ν T ε : ℝ)
    (f : ℝ → L2) (x : L2) (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) : Prop :=
  ∃ c : ι → ℝ → ℝ, Signals T c ∧
    ∃ u : ℝ → L2, Solution ν T x (total f G c) u ∧
      ∃ y : V r, forget r y.val = u T ∧
        hsNorm r (u T - forget r v.val) < ε ∧ L y = L v

/-- The force, observation and endpoint quantifiers of (2.7) with an
independent real signal on each member of the given finite family. -/
def Controls (G : ι → C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, 1 ≤ k →
  ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  ∀ x : L2, Velocity x → ∀ v : V r,
  mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ L : V r →L[ℝ] (Fin k → ℝ), Hits G ν T ε f x v L

def LastJump (G : ι → C(Torus, Registry.Plane)) (m : ℕ) (ν T : ℝ) (f : ℝ → L2)
    (he : FreeEndpoint m ν T f) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
  ∀ b : phase m, ∀ V : C(K,strong m),
    (evolution K G m ν T f he).Relates (ContinuousMap.const K b)
      (ContinuousMap.const K b +
        ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction m) V)

/-- Compact families of smooth mean-free terminal variations, realized
to arbitrary accuracy by the specified physical force family. -/
def LastApprox (G : ι → C(Torus, Registry.Plane)) (ν T : ℝ) (f : ℝ → L2)
    (x : L2) (b : phase m) : Prop :=
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K],
    ∀ D : C(K,strong m), ∀ δ : ℝ, 0 < δ → ∃ U : C(K,phase m),
      (∀ p, Reach G ν f 0 T x (realization m (U p).val)) ∧
      ∀ p, dist (U p) (b + ForcedSpace.direction m (D p)) < δ

theorem approx_of_last_jump (hT : 0 < T) (hu : Solution ν T x f u)
    (w : ℝ → phase m) (hw : ContinuousOn w (Icc (T/2) T))
    (hwe : ∀ t ∈ Icc (T/2) T, realization m (w t).val = u t)
    {he : FreeEndpoint m ν T f} (hj : LastJump G m ν T f he) :
    LastApprox G ν T f x (w T) := by
  intro K _ _ _ D δ hδ
  let e := evolution K G m ν T f he
  obtain ⟨a,ha,U,hU,herr⟩ := Periodic.jump_at_endpoint e hT le_rfl w hw _ (hj K (w T) D) δ hδ
  have ha₀ := (half_pos hT).trans ha.1
  have hreach (p : K) : Reach G ν f 0 T x (realization m (U p).val) := by
    have hp : Reach G ν f 0 a x (u a) := by
      apply Reach.of_free (u := u)
      · simpa only [sub_zero,zero_add] using solution_restrict hu ha.2.le
      · rw [sub_zero]
    rw [← hwe a (Ioo_subset_Icc_self ha)] at hp
    exact Reach.append ha₀.le ha.2.le hp (hU.2 p)
  exact ⟨U,hreach,herr⟩

theorem last_variations (hle : r ≤ m) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0) (hu : Solution ν T x f u)
    (w : ℝ → phase m)
    (hwe : ∀ t ∈ Icc (T/2) T, realization m (w t).val = u t)
    (hj : LastApprox G ν T f x (w T))
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (D : C(K,strong m)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : C(K,variations r),
      (∀ p, Reach G ν f 0 T x
        (forget r (observePhase hle (w T) + (Z p : H r)))) ∧
      ∀ p, ‖Z p - inclusion hle (D p)‖ < ε := by
  let L := observePhase hle
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    (L.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨U,hreach,herr⟩ := hj D δ hδ
  have hB : forget r (L (w T)) = u T :=
    (forget_phase _ _).trans (hwe T (right_mem_Icc.mpr (half_lt_self hT).le))
  have hm (p : K) : L (U p) - L (w T) ∈ variations r := by
    obtain ⟨hv,hmean⟩ := reached_mean hT hx hf hr hG (hreach p)
    apply difference_mem
    · rw [show forget r (L (U p)) = _ from forget_phase _ _]
      exact hv
    · rw [hB]
      exact hu.solenoidal T (right_mem_Icc.mpr hT.le)
    · rw [hB, Periodic.energy_mean hT hx hf hr hu, show forget r (L (U p)) = _ from forget_phase _ _]
      exact hmean
  let Z : C(K,variations r) := ⟨fun p => ⟨L (U p) - L (w T), hm p⟩,
    ((L.continuous.comp U.continuous).sub continuous_const).subtype_mk _⟩
  refine ⟨Z,?_,?_⟩
  · intro p
    change Reach _ ν f 0 T x (forget r (L (w T) + (L (U p) - L (w T))))
    rw [add_sub_cancel, show forget r (L (U p)) = _ from forget_phase _ _]
    exact hreach p
  · intro p
    have hp : dist (U p - (w T + ForcedSpace.direction m (D p))) 0 < δ := by
      rw [dist_zero_right,← dist_eq_norm]
      exact herr p
    have hz := hclose hp
    rw [L.map_zero,dist_zero_right,L.map_sub,L.map_add] at hz
    rw [← Submodule.norm_coe]
    change ‖L (U p) - L (w T) - L (ForcedSpace.direction m (D p))‖ < ε
    rwa [sub_sub]

/-- The finite-dimensional exact observation follows from availability,
without any additional regularity of the drive or target. -/
theorem hits_of_last_approx (hle : r ≤ m) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0)
    (hx : Velocity x) (hu : Solution ν T x f u)
    (w : ℝ → phase m)
    (hwe : ∀ t ∈ Icc (T/2) T, realization m (w t).val = u t)
    (hj : LastApprox G ν T f x (w T))
    (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    {k : ℕ} (L : V r →L[ℝ] (Fin k → ℝ)) : Hits G ν T ε f x v L := by
  have ht := half_lt_self hT
  let B := observePhase hle (w T)
  have hB : forget r B = u T := (forget_phase _ _).trans (hwe T (right_mem_Icc.mpr ht.le))
  have hv : Velocity (forget r B) := by rw [hB]; exact hu.solenoidal T (right_mem_Icc.mpr hT.le)
  let target : variations r := ⟨v.val-B, difference_mem v.property hv
    (by rw [hB,Periodic.energy_mean hT hx hf hr hu]; exact hm)⟩
  let attainable : Set (variations r) :=
    {q | Reach G ν f 0 T x (forget r (B + q.val))}
  obtain ⟨A,hA⟩ := Periodic.extend_observation L
  obtain ⟨q,hq,hd,hp⟩ := Periodic.match_compact
    (inclusion hle) (inclusion_dense hle) (A.domRestrict (variations r)) attainable
    target (ε/period) (div_pos hε period_pos)
    (fun _ _ _ _ => last_variations hle hT hx hf hr hG hu w hwe hj)
  have hreach : Reach G ν f 0 T x (forget r (B+q.val)) := hq
  obtain ⟨c,hc,U,hU,hfinal⟩ := hreach.at_zero
  have hy : Velocity (forget r (B+q.val)) := by
    rw [← hfinal]
    exact hU.solenoidal T (right_mem_Icc.mpr hT.le)
  let y : V r := ⟨B+q.val,hy⟩
  have hdif : y.val - v.val = q.val - target.val := by
    change B + q.val - v.val = q.val - (v.val - B)
    abel
  refine ⟨c,hc,U,hU,y,hfinal.symm,?_,?_⟩
  · have hend : U T = forget r y.val := hfinal
    rw [hend,← map_sub,SobolevObservations.hsNorm_eq,hdif,mul_comm]
    exact (lt_div_iff₀ period_pos).mp hd
  · rw [← hA y,← hA v,← sub_eq_zero,← map_sub,hdif,map_sub,sub_eq_zero]
    exact hp

theorem hits_of_last_jump (hle : r ≤ m) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0) {he : FreeEndpoint m ν T f} (hj : LastJump G m ν T f he)
    (hx : Velocity x) (hu : Solution ν T x f u)
    (w : ℝ → phase m) (hw : ContinuousOn w (Icc (T/2) T))
    (hwe : ∀ t ∈ Icc (T/2) T, realization m (w t).val = u t)
    (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    {k : ℕ} (L : V r →L[ℝ] (Fin k → ℝ)) : Hits G ν T ε f x v L := by
  exact hits_of_last_approx hle hT hε hf hr hG hx hu w hwe
    (approx_of_last_jump hT hu w hw hwe hj) v hm L

end Planar.FiniteControls
