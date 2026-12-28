module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Projection

/-!
# Compact families in a prescribed mean class

The uncontrolled solution at time T supplies a reference point b. The
available increments need only be dense in a space of variations S, not
in the space V of incoming states. The inclusion j sends the variations
into V, while i measures the terminal error in a possibly weaker space X.
The image of the variations is dense in a subspace M of X. In the fluid
equations M consists of the solenoidal fields with zero spatial mean.

The observations are restricted to M before applying Brouwer's theorem.
Consequently observations that already follow from the mean law do not
affect the dimension of the parameter ball.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Families

open Set Metric

variable {S V X : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

section Parameters

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Approximate the whole family of increments in S and then map it
into the ambient state space. This works even when the increments
cannot approximate any vector outside a proper subspace of V. -/
theorem relates_add_of_dense_image (e : Evolution C(K,V))
    (hid : ∀ U, e.Relates U U) (j : S →L[ℝ] V) (D : Set S) (hD : Dense D)
    (hdir : ∀ d ∈ D, ∀ U : C(K,V), ∀ a : C(K,ℝ),
      e.Relates U (U + a • ContinuousMap.const K (j d)))
    (U : C(K,V)) (W : C(K,S)) :
    e.Relates U (U + (ContinuousLinearMap.compLeftContinuous ℝ K j) W) := by
  classical
  let J := ContinuousLinearMap.compLeftContinuous ℝ K j
  let A := {Z : C(K,S) | e.Relates U (U + J Z)}
  have hc : IsClosed A := (e.isClosed_targets U).preimage
    (continuous_const.add J.continuous)
  change W ∈ A
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,a,ha⟩ := finite_combination_approximation D hD W ε hε
  let f : s → C(K,S) := fun d => a d • ContinuousMap.const K ((d : D) : S)
  have hf : ∀ d, J (f d) = a d • ContinuousMap.const K (j ((d : D) : S)) := by
    intro d
    ext p
    change j (a d p • ((d : D) : S)) = a d p • j ((d : D) : S)
    exact map_smul j _ _
  have hfin : ∀ t : Finset s, ∀ Y : C(K,V),
      e.Relates Y (Y + J (∑ d ∈ t, f d)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro Y; simpa using hid Y
    | @insert d t hd ih =>
      intro Y
      rw [Finset.sum_insert hd, map_add, ← add_assoc, hf]
      exact e.trans (hdir _ (d : D).property Y (a d)) (ih _)
  exact ⟨∑ d, f d, hfin Finset.univ U, by rwa [dist_comm]⟩

/-- The family comprises actual solutions on a common final interval.
The terminal reference is b, but the incoming state on an interval
starting at a is the uncontrolled state at a, not the state at T. -/
structure TerminalFiberData (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (j : S →L[ℝ] V) (i : V →L[ℝ] X) (M : Submodule ℝ X)
    (b : V) (D : Set S) (attainable : Set X) where
  evolution : Evolution C(K,V)
  time_pos : 0 < evolution.terminalTime
  incoming : ℝ → C(K,V)
  incoming_continuous : ContinuousAt incoming evolution.terminalTime
  reference : incoming evolution.terminalTime = ContinuousMap.const K b
  idle : ∀ U, evolution.Relates U U
  directions : ∀ d ∈ D, ∀ U : C(K,V), ∀ a : C(K,ℝ),
    evolution.Relates U (U + a • ContinuousMap.const K (j d))
  endpoint_mem : ∀ a U, 0 ≤ a → a < evolution.terminalTime →
    evolution.reaches a evolution.terminalTime (incoming a) U →
    ∀ p, i (U p) ∈ attainable ∧ i (U p) - i b ∈ M

/-- The attained increments belong to M exactly, while approximation
takes place in the norm of X. The control window may be arbitrarily short. -/
theorem TerminalFiberData.approximate {j : S →L[ℝ] V} {i : V →L[ℝ] X}
    {M : Submodule ℝ X} {b : V} {D : Set S} {attainable : Set X}
    (data : TerminalFiberData K j i M b D attainable) (hD : Dense D)
    (k : S →L[ℝ] M) (hk : ∀ s, (k s : X) = i (j s))
    (W : C(K,S)) (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ a, 0 ≤ a ∧ a < data.evolution.terminalTime ∧
      data.evolution.terminalTime - a < τ ∧
      ∃ U : C(K,V), data.evolution.reaches a data.evolution.terminalTime (data.incoming a) U ∧
      ∃ Z : C(K,M), (∀ p, i b + (Z p : X) = i (U p)) ∧
        (∀ p, i b + (Z p : X) ∈ attainable) ∧ (∀ p, ‖Z p - k (W p)‖ < ε) := by
  let B := ContinuousMap.const K b
  let J := ContinuousLinearMap.compLeftContinuous ℝ K j
  have hrel : data.evolution.Relates (data.incoming data.evolution.terminalTime)
      (B + J W) := by
    rw [data.reference]
    exact relates_add_of_dense_image data.evolution data.idle j D hD data.directions B W
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    (i.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨a,ha,haT,haτ,U,hU,herr⟩ := data.evolution.last_interval data.time_pos
    data.incoming data.incoming_continuous hrel δ hδ τ hτ
  have hu := data.endpoint_mem a U ha haT hU
  let Z : C(K,M) := ⟨fun p => ⟨i (U p) - i b, (hu p).2⟩,
    ((i.continuous.comp U.continuous).sub continuous_const).subtype_mk _⟩
  have hz : ∀ p, i b + (Z p : X) = i (U p) := fun p => add_sub_cancel _ _
  refine ⟨a,ha,haT,haτ,U,hU,Z,hz,fun p => by rw [hz]; exact (hu p).1,?_⟩
  intro p
  have hp : dist (U p - (b + j (W p))) 0 < δ := by
    rw [dist_zero_right, ← dist_eq_norm]
    exact (ContinuousMap.dist_lt_iff hδ).mp herr p
  have hv := hclose hp
  rw [map_zero, dist_zero_right, map_sub, map_add] at hv
  rw [← Submodule.norm_coe, Submodule.coe_sub, hk]
  change ‖i (U p) - i b - i (j (W p))‖ < ε
  rwa [sub_sub]

end Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Approximation and exact finite-dimensional observations on the
affine space i b + M. No surjectivity on M is needed for P. -/
theorem approximate_and_match_on_fiber
    (j : S →L[ℝ] V) (i : V →L[ℝ] X) (M : Submodule ℝ X)
    (k : S →L[ℝ] M) (hk : ∀ s, (k s : X) = i (j s)) (hd : DenseRange k)
    (b : V) (P : X →L[ℝ] E) (D : Set S) (hD : Dense D) (attainable : Set X)
    (hdata : ∀ r : ℝ, 0 < r → Nonempty
      (TerminalFiberData (closedBall (0 : (P.comp M.subtypeL).range) r)
        j i M b D attainable))
    (target : X) (ht : target - i b ∈ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, y - i b ∈ M ∧ ‖y - target‖ < ε ∧ P y = P target := by
  let Q := P.comp M.subtypeL
  let B : Set M := {z | i b + (z : X) ∈ attainable}
  let x : M := ⟨target - i b, ht⟩
  have hfamily : ∀ r : ℝ, 0 < r → ∀ W : C(closedBall (0 : Q.range) r,S),
      ∀ η : ℝ, 0 < η →
      ∃ Z : C(closedBall (0 : Q.range) r,M),
        (∀ p, Z p ∈ B) ∧ (∀ p, ‖Z p - k (W p)‖ < η) := by
    intro r hr W η hη
    obtain ⟨data⟩ := hdata r hr
    obtain ⟨_,_,_,_,_,_,Z,_,hZ,herr⟩ := data.approximate hD k hk W η hη 1 zero_lt_one
    exact ⟨Z,hZ,herr⟩
  obtain ⟨z,hz,herr,hobs⟩ :=
    Projection.approximate_and_match k hd Q B hfamily x ε hε
  refine ⟨i b + (z : X),hz,by rw [add_sub_cancel_left]; exact z.property,?_,?_⟩
  · rw [← Submodule.norm_coe, Submodule.coe_sub] at herr
    have he : i b + (z : X) - target = (z : X) - (x : X) := by
      change i b + (z : X) - target = (z : X) - (target - i b)
      abel
    rwa [he]
  · change P (z : X) = P (target - i b) at hobs
    rw [map_add, hobs, map_sub, add_sub_cancel]

end ControlFoundations.Families
