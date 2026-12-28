module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Terminal
public import ControlFoundations.Families
public import Mathlib.Tactic

/-!
# The last jump in the energy topology

Fix the preterminal time b. We use a consequence of short-time
availability. A jump must act on every previously attained compact family
at b, to arbitrary accuracy in the strong norm. We take the closure of
the set of such families before translations.

The submodule argument adapts ControlFoundations.ForcedSpace to the physical
bounded-domain endpoint with homogeneous Lions conditions.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {ν b T : ℝ}
variable {u₀ W : H Ω} {F : ℝ → H Ω}
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- A family with common support and joint continuity of every derivative. -/
def families (K : Type*) [TopologicalSpace K] (c : Chart Ω Γ) (ν b : ℝ)
    (u₀ : H Ω) (F : ℝ → H Ω) (W : H Ω) : Set C(K,X Ω) :=
  {U | ∃ (α : K → ℝ → ℝ) (J : Set ℝ), IsCompact J ∧ J ⊆ Ioo 0 b ∧
    (∀ n : ℕ, Continuous (fun p : K × ℝ => iteratedDeriv n (α p.1) p.2)) ∧
    ∀ p, Pulse b (α p) ∧ tsupport (α p) ⊆ J ∧
      Endpoint c ν b u₀ (load F W (α p)) (fun _ => 0) (fun _ => 0) (val Ω (U p))}
omit [CompactSpace K] in
theorem families_nonempty (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hν : 0 < ν) (hb : 0 < b) (hx : u₀ ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) (W : H Ω) :
    (families K c ν b u₀ F W).Nonempty := by
  have hzero : Pulse b (fun _ => 0) := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  obtain ⟨z,hz⟩ := pulse_solution dom c hν hb hx hf W hzero
  refine ⟨ContinuousMap.const K z,fun _ _ => 0,∅,isCompact_empty,empty_subset _,?_,?_⟩
  · intro n
    have he : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = (fun _ => 0) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iteratedDeriv_succ,ih]; funext t; simp
    simp only [he]
    exact continuous_const
  · intro p
    exact ⟨hzero,by simp,hz⟩

/-- Translation by an arbitrary continuous multiple of one direction. -/
def directions (D : Set C(K,X Ω)) : Submodule ℝ (X Ω) where
  carrier := {z | ∀ U ∈ closure D, ∀ a : C(K,ℝ),
     U + a • ContinuousMap.const K z ∈ closure D}
  zero_mem' := by
    intro U hU a
    have hz : a • ContinuousMap.const K (0 : X Ω) = 0 := by
      ext1 p
      exact smul_zero (a p)
    rwa [hz,add_zero]
  add_mem' := by
    intro x y hx hy U hU a
    have h := hy _ (hx U hU a) a
    have he : U + a • ContinuousMap.const K x + a • ContinuousMap.const K y =
        U + a • ContinuousMap.const K (x+y) := by
      ext1 p
      change U p + a p • x + a p • y = U p + a p • (x+y)
      rw [smul_add,add_assoc]
    rwa [he] at h
  smul_mem' := by
    intro r x hx U hU a
    have h := hx U hU (a * ContinuousMap.const K r)
    have he : U + (a * ContinuousMap.const K r) • ContinuousMap.const K x =
        U + a • ContinuousMap.const K (r • x) := by
      ext1 p
      change U p + (a p * r) • x = U p + a p • (r • x)
      rw [smul_smul]
    rwa [he] at h

omit [CompactSpace K] in
theorem directions_closed (D : Set C(K,X Ω)) : IsClosed (directions D : Set (X Ω)) := by
  apply isClosed_of_closure_subset
  intro z hz U hu a
  let L := fun x : X Ω => U + a • ContinuousMap.const K x
  have hc : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (U.continuous.comp continuous_snd).add
      ((a.continuous.comp continuous_snd).smul continuous_fst)
  exact closure_minimal (s := (directions D : Set (X Ω))) (t := L ⁻¹' closure D)
    (fun _ h => h U hu a) (isClosed_closure.preimage hc) hz

/-- It suffices to implement the jump on previously attained families. -/
theorem of_jump {D : Set C(K,X Ω)} {z : X Ω}
    (h : ∀ U ∈ D, ∀ a : C(K,ℝ), ∀ δ : ℝ, 0 < δ →
      ∃ V ∈ D, dist (U + a • ContinuousMap.const K z) V < δ) :
    z ∈ directions D := by
  intro U hU a
  have hc : Continuous (fun V : C(K,X Ω) => V + a • ContinuousMap.const K z) :=
    continuous_id.add continuous_const
  exact closure_minimal (s := D)
    (t := (fun V : C(K,X Ω) => V + a • ContinuousMap.const K z) ⁻¹' closure D)
    (fun V hv => Metric.mem_closure_iff.mpr (h V hv a)) (isClosed_closure.preimage hc) hU
variable [T2Space K]

private theorem translate_close {E : Type*} [NormedAddCommGroup E]
    (x y z : E) {ε : ℝ} (h : dist z (y-x) < ε) : dist y (x+z) < ε := by
  rw [dist_comm,dist_eq_norm,show x+z-y = z-(y-x) by abel]
  exact (dist_eq_norm z (y-x)) ▸ h

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The closure is taken in H¹ first. The second closure is taken only
after the projection into energy space. This order allows for circulation. -/
theorem dense_families (dom : Domain Ω Γ) (D : Set C(K,X Ω)) (hn : D.Nonempty)
    (hA : ∀ z : X Ω, circulation z = 0 → z ∈ directions D) :
    DenseRange (fun u : D =>
      (ContinuousLinearMap.compLeftContinuous ℝ K (energy Ω)) u.val) := by
  classical
  let J := ContinuousLinearMap.compLeftContinuous ℝ K (energy Ω)
  let M := (directions D).map (energy Ω).toLinearMap
  let B := Set.range (fun u : D => J u.val)
  have liftClosure : ∀ U ∈ closure D, J U ∈ closure B := by
    intro U hU
    exact closure_minimal (s := D) (t := J ⁻¹' closure B)
      (fun V hV => subset_closure ⟨⟨V,hV⟩,rfl⟩) (isClosed_closure.preimage J.continuous) hU
  obtain ⟨U,hU⟩ := hn
  intro Y
  change Y ∈ closure B
  have hDense : Dense (M : Set (Solenoidal Ω)) := energy_dense dom _ hA
  have lift : ∀ d : M, ∃ z ∈ directions D, energy Ω z = d.val := fun d => d.property
  choose Z hZ hproj using lift
  have heB : closure (closure B) = closure B := isClosed_closure.closure_eq
  rw [← heB]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,a,ha⟩ := ControlFoundations.Families.finite_combination_approximation
    (M : Set (Solenoidal Ω)) hDense (Y - J U) ε hε
  let f : s → C(K,X Ω) := fun d => a d • ContinuousMap.const K (Z d.val)
  have add : ∀ t : Finset s, U + ∑ d ∈ t, f d ∈ closure D := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (show U ∈ closure D from subset_closure hU)
    | @insert d t hdt ih =>
      rw [Finset.sum_insert hdt,add_comm (f d),← add_assoc]
      exact hZ d.val _ ih (a d)
  refine ⟨J (U + ∑ d, f d),liftClosure _ (add Finset.univ),?_⟩
  have he (d : s) : J (f d) = a d • ContinuousMap.const K (d.val : Solenoidal Ω) := by
    ext1 p
    change energy Ω (a d p • Z d.val) = a d p • (d.val : Solenoidal Ω)
    rw [map_smul,hproj]
  rw [map_add,map_sum]
  simp only [he]
  exact translate_close (J U) Y _ ha

/-- Availability needed in the last jump. It has no terminal matching
hypothesis and quantifies only over the zero-circulation directions. -/
def LastJumps (c : Chart Ω Γ) (ν T : ℝ) (u₀ : H Ω) (F : ℝ → H Ω) (W : H Ω) : Prop :=
  ∀ b ∈ Ioo (T/2) T, ∀ (K : Type) [MetricSpace K] [CompactSpace K],
    ∀ z : X Ω, circulation z = 0 → z ∈ directions (families K c ν b u₀ F W)

set_option maxHeartbeats 1500000 in
/-- The dynamical hypothesis is
the action of the available jumps on families of interior solutions. -/
theorem control_of_last_jumps (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hx : u₀ ∈ Solenoidal Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hj : LastJumps c ν T u₀ F W)
    {k : ℕ} (P : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable c ν T u₀ F W, ‖y-v‖ < ε ∧ P y = P v := by
  refine terminal dom hν hT hf P ?_ v ε hε
  intro b hb s R r _ η hη
  let K := ↥(closedBall (0 : P.range) r)
  let D := families K c ν b u₀ F W
  have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
  have hn : D.Nonempty :=
    families_nonempty dom c hν ((half_pos hT).trans hb.1) hx hfb W
  let Y : C(K,Solenoidal Ω) := ⟨fun p => energy Ω (s + R p),
    (energy Ω).continuous.comp
      (continuous_const.add (R.continuous.comp continuous_subtype_val))⟩
  obtain ⟨U,hclose⟩ := (dense_families dom D hn (hj b hb K)).exists_dist_lt Y hη
  let J := ContinuousLinearMap.compLeftContinuous ℝ K (energy Ω)
  have hu : dist (J U.val) Y < η := by
    rw [dist_comm]
    exact hclose
  refine ⟨J U.val,?_,?_⟩
  · intro p
    obtain ⟨α,_,_,_,_,ha⟩ := U.property
    exact ⟨U.val p,⟨α p,(ha p).1,(ha p).2.2⟩,rfl⟩
  · intro p
    have he := (ContinuousMap.dist_lt_iff hη).mp hu p
    rw [dist_eq_norm] at he
    exact he

end Planar.Interior
