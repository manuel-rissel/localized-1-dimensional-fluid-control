module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push

/-!
# Uniform changes of continuous families on shrinking intervals

The state space in this file may itself be a space of continuous maps with
its uniform norm. In that case each reachability witness is a whole family
of controls with continuous parameter dependence. None of the arguments
selects controls separately at the individual parameter values.

The evolution relation records exact initial and terminal times. Its
concatenation hypothesis is the usual concatenation of controls; existence
of an endpoint is used to fill the finitely many intervals on which a
small-time estimate is not yet applicable.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Families
open Set Metric Filter
open scoped Topology

/-- An evolution relation with an admissible fixed time interval. -/
structure Evolution (X : Type*) where
  terminalTime : ℝ
  reaches : ℝ → ℝ → X → X → Prop
  concatenate : ∀ {a b c x y z}, reaches a b x y → reaches b c y z → reaches a c x z
  endpoint : ∀ a b, 0 ≤ a → b ≤ terminalTime → a < b → ∀ x, ∃ z, reaches a b x z

namespace Evolution
variable {X : Type*} [PseudoMetricSpace X] (S : Evolution X)

/-- A change that works uniformly for all nearby incoming states and all
sufficiently short positive intervals, irrespective of their position. -/
def Relates (x z : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    ∀ a b, 0 ≤ a → b ≤ S.terminalTime → a < b → b-a < δ →
    ∀ x', dist x' x < δ → ∃ z', S.reaches a b x' z' ∧ dist z' z < ε

theorem trans {x y z : X} (hxy : S.Relates x y) (hyz : S.Relates y z) :
    S.Relates x z := by
  intro ε hε
  obtain ⟨δ₂,hδ₂,h₂⟩ := hyz ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := hxy δ₂ hδ₂
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro a b ha hb hab hlen x' hx'
  let m := (a+b)/2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hma : 0 ≤ m := ha.trans ham.le
  have hmT : m ≤ S.terminalTime := hmb.le.trans hb
  have hl₁ : m-a < δ₁ := by have := min_le_left δ₁ δ₂; dsimp [m]; linarith
  have hl₂ : b-m < δ₂ := by have := min_le_right δ₁ δ₂; dsimp [m]; linarith
  obtain ⟨y',hy',hey⟩ := h₁ a m ha hmT ham hl₁ x'
    (hx'.trans_le (min_le_left _ _))
  obtain ⟨z',hz',hez⟩ := h₂ m b hma hb hmb hl₂ y' hey
  exact ⟨z',S.concatenate hy' hz',hez⟩

/-- Closure is in the metric of the family space, hence in the uniform
norm when the states are continuous families. -/
theorem closed_target {x z : X}
    (h : z ∈ closure {y | S.Relates x y}) : S.Relates x z := by
  intro ε hε
  obtain ⟨y,hy,hzy⟩ := Metric.mem_closure_iff.mp h (ε/2) (by positivity)
  obtain ⟨δ,hδ,hδprop⟩ := hy (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab hlen x' hx'
  obtain ⟨y',hr,he⟩ := hδprop a b ha hb hab hlen x' hx'
  refine ⟨y',hr,?_⟩
  have hzy' : dist y z < ε/2 := by simpa only [dist_comm] using hzy
  exact (dist_triangle y' y z).trans_lt (by linarith)

theorem isClosed_targets (x : X) : IsClosed {y | S.Relates x y} :=
  isClosed_of_closure_subset (fun _ h => S.closed_target h)

/-- The sequential formulation permits arbitrary convergent incoming
families, including the actual endpoints of preceding controls. -/
def Sequential (x z : X) : Prop :=
  ∀ a b : ℕ → ℝ,
    (∀ n, 0 ≤ a n ∧ b n ≤ S.terminalTime ∧ a n < b n) →
    Tendsto (fun n => b n-a n) atTop (𝓝 0) →
    ∀ v : ℕ → X, Tendsto v atTop (𝓝 x) →
    ∃ w : ℕ → X, (∀ n, S.reaches (a n) (b n) (v n) (w n)) ∧
      Tendsto w atTop (𝓝 z)

/-- The epsilon-delta definition selects entire families along a sequence.
Approximate minimizers of the distance to the attainable endpoints supply
a single sequence whose errors tend to zero. -/
theorem sequential_of_relates {x z : X} (h : S.Relates x z) : S.Sequential x z := by
  intro a b hab htime v hv
  let A : ℕ → Set X := fun n => {w | S.reaches (a n) (b n) (v n) w}
  have hA : ∀ n, (A n).Nonempty := fun n =>
    S.endpoint (a n) (b n) (hab n).1 (hab n).2.1 (hab n).2.2 (v n)
  have hnear : ∀ ε > 0, ∀ᶠ n in atTop, infDist z (A n) < ε := by
    intro ε hε
    obtain ⟨δ,hδ,hδprop⟩ := h ε hε
    have ht : ∀ᶠ n in atTop, b n-a n < δ := htime.eventually (Iio_mem_nhds hδ)
    have hx : ∀ᶠ n in atTop, dist (v n) x < δ := (Metric.tendsto_nhds.mp hv) δ hδ
    filter_upwards [ht,hx] with n hn hnv
    obtain ⟨w,hw,he⟩ := hδprop (a n) (b n) (hab n).1 (hab n).2.1
      (hab n).2.2 hn (v n) hnv
    exact (infDist_lt_iff (hA n)).mpr ⟨w,hw,by simpa only [dist_comm] using he⟩
  have hd : Tendsto (fun n => infDist z (A n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hnear ε hε] with n hn
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg infDist_nonneg] using hn
  let e : ℕ → ℝ := fun n => 1/(n+1 : ℝ)
  have hepos : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [e,one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have hex : ∀ n, ∃ w ∈ A n, dist z w < infDist z (A n)+e n := by
    intro n
    exact (infDist_lt_iff (hA n)).mp (lt_add_of_pos_right _ (hepos n))
  choose w hw he using hex
  refine ⟨w,hw,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsum : Tendsto (fun n => infDist z (A n)+e n) atTop (𝓝 0) := by
    simpa using hd.add he0
  filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with n hn
  exact (dist_comm (w n) z ▸ he n).trans hn

/-- The sequential and epsilon-delta formulations are equivalent. -/
theorem relates_of_sequential {x z : X} (h : S.Sequential x z) : S.Relates x z := by
  classical
  by_contra hnot
  unfold Relates at hnot
  push Not at hnot
  obtain ⟨ε,hεpos,hfails⟩ := hnot
  let e : ℕ → ℝ := fun n => 1/(n+1 : ℝ)
  have hepos : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [e,one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have hchoice : ∀ n, ∃ a b, 0 ≤ a ∧ b ≤ S.terminalTime ∧ a < b ∧ b-a < e n ∧
      ∃ v, dist v x < e n ∧ ∀ w, S.reaches a b v w → ε ≤ dist w z := by
    intro n
    exact hfails (e n) (hepos n)
  choose a b ha hb hab hlen v hv hfail using hchoice
  have htime : Tendsto (fun n => b n-a n) atTop (𝓝 0) :=
    squeeze_zero (fun n => le_of_lt (sub_pos.mpr (hab n))) (fun n => (hlen n).le) he0
  have hx : Tendsto v atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [he0.eventually (Iio_mem_nhds hδ)] with n hn
    exact (hv n).trans hn
  obtain ⟨w,hw,hlim⟩ := h a b (fun n => ⟨ha n,hb n,hab n⟩) htime v hx
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp hlim) ε hεpos).exists
  exact (hfail n (w n) (hw n)).not_gt hn

theorem relates_iff_sequential {x z : X} : S.Relates x z ↔ S.Sequential x z :=
  ⟨S.sequential_of_relates,S.relates_of_sequential⟩

/-- The incoming state is evaluated at the actual beginning of the last
interval. Continuity of the uncontrolled evolution at the terminal time
supplies the required closeness to the nominal incoming state. -/
theorem last_interval (hT : 0 < S.terminalTime) (I : ℝ → X)
    (hI : ContinuousAt I S.terminalTime) {z : X}
    (h : S.Relates (I S.terminalTime) z)
    (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ a, 0 ≤ a ∧ a < S.terminalTime ∧ S.terminalTime-a < τ ∧
      ∃ w, S.reaches a S.terminalTime (I a) w ∧ dist w z < ε := by
  obtain ⟨δ,hδ,hδprop⟩ := h ε hε
  obtain ⟨ρ,hρ,hcont⟩ := Metric.continuousAt_iff.mp hI δ hδ
  obtain ⟨d,hd,hdb⟩ := exists_between (lt_min hT (lt_min hδ (lt_min hρ hτ)))
  have hdT : d < S.terminalTime := hdb.trans_le (min_le_left _ _)
  have hdd : d < δ := (hdb.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hdr : d < ρ := ((hdb.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_left _ _)
  have hdt : d < τ := ((hdb.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_right _ _)
  have ha : 0 ≤ S.terminalTime-d := by linarith
  have hab : S.terminalTime-d < S.terminalTime := by linarith
  have hlen : S.terminalTime-(S.terminalTime-d) < δ := by linarith
  have hx : dist (I (S.terminalTime-d)) (I S.terminalTime) < δ := by
    apply hcont
    simpa only [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hd] using hdr
  obtain ⟨w,hw,he⟩ := hδprop (S.terminalTime-d) S.terminalTime ha le_rfl hab
    hlen (I (S.terminalTime-d)) hx
  exact ⟨S.terminalTime-d,ha,hab,by linarith,w,hw,he⟩

end Evolution

section CompactFamilies
variable {P V : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous maps with values in a normed space can be approximated
uniformly by finite sums of dense directions with continuous scalar
coefficients. The finite partition is common to all parameter values. -/
theorem finite_combination_approximation (D : Set V) (hD : Dense D)
    (W : C(P,V)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset D, ∃ a : s → C(P,ℝ),
      dist (∑ v : s, a v • ContinuousMap.const P ((v : D) : V)) W < ε := by
  classical
  let U : D → Set P := fun d => W ⁻¹' ball (d : V) (ε/2)
  have hU : ∀ d, IsOpen (U d) := fun d => isOpen_ball.preimage W.continuous
  have hcover : (univ : Set P) ⊆ ⋃ d : D, U d := by
    intro p _
    obtain ⟨v,hv,hclose⟩ := Metric.mem_closure_iff.mp (hD (W p)) (ε/2) (by positivity)
    exact mem_iUnion_of_mem ⟨v,hv⟩ hclose
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hcover' : (univ : Set P) ⊆ ⋃ d : s, U d := by
    intro p hp
    obtain ⟨d,hd⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hds,hpU⟩ := mem_iUnion.mp hd
    exact mem_iUnion_of_mem ⟨d,hds⟩ hpU
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ (fun d : s => U d) (fun d => hU d) (locallyFinite_of_finite _) hcover'
  refine ⟨s,fun d => ρ d,?_⟩
  have hbound : ∀ p, ‖(∑ d : s, ρ d • ContinuousMap.const P ((d : D) : V)) p - W p‖ ≤ ε/2 := by
    intro p
    have hsum : ∑ d : s, ρ d p = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ p)
    have he : (∑ d : s, ρ d • ContinuousMap.const P ((d : D) : V)) p - W p =
        ∑ d : s, (ρ d p) • (((d : D) : V)-W p) := by
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply',ContinuousMap.const_apply]
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]
    rw [he]
    calc
      ‖∑ d : s, (ρ d p) • (((d : D) : V)-W p)‖
          ≤ ∑ d : s, ‖(ρ d p) • (((d : D) : V)-W p)‖ := norm_sum_le _ _
      _ ≤ ∑ d : s, (ρ d p)*(ε/2) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hz : ρ d p = 0
        · simp [hz]
        have hmem : p ∈ U d := hρ d (subset_tsupport _ (by exact hz))
        have hd : ‖(((d : D) : V)-W p)‖ < ε/2 := by
          simpa only [U,mem_preimage,mem_ball,dist_eq_norm,norm_sub_rev] using hmem
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg d p)]
        exact mul_le_mul_of_nonneg_left hd.le (ρ.nonneg d p)
      _ = ε/2 := by rw [← Finset.sum_mul,hsum,one_mul]
  rw [dist_eq_norm]
  have hb : ‖(∑ d : s, ρ d • ContinuousMap.const P ((d : D) : V))-W‖ ≤ ε/2 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    simpa only [ContinuousMap.sub_apply] using hbound
  exact hb.trans_lt (by linarith)

/-- A compact family has a uniform approximation taking values in a
dense linear subspace. In particular, all parameters can share a finite
set of smooth time coefficients with compact support. -/
theorem submodule_family_approximation (L : Submodule ℝ V) (hL : Dense (L : Set V))
    (W : C(P,V)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : C(P,V), (∀ p, U p ∈ L) ∧ dist U W < ε := by
  classical
  obtain ⟨s,a,ha⟩ := finite_combination_approximation (L : Set V) hL W ε hε
  refine ⟨∑ d : s, a d • ContinuousMap.const P ((d : L) : V),?_,ha⟩
  intro p
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply',ContinuousMap.const_apply]
  exact L.sum_mem (fun d _ => L.smul_mem (a d p) (d : L).property)

/-- Regularizing a compact family of coefficients preserves uniform
endpoint accuracy whenever the endpoint depends jointly continuously on
the parameter and the coefficients. This uses a single finite family of
regular coefficients, rather than a selection at each parameter value. -/
theorem submodule_approximation_with_endpoints {Y : Type*} [PseudoMetricSpace Y]
    (L : Submodule ℝ V) (hL : Dense (L : Set V)) (W : C(P,V))
    (F : C(P × V,Y)) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ U : C(P,V), (∀ p, U p ∈ L) ∧ dist U W < η ∧
      ∀ p, dist (F (p,U p)) (F (p,W p)) < ε := by
  let output : C(P,V) → C(P,Y) := fun Z =>
    ⟨fun p => F (p,Z p), F.continuous.comp (continuous_id.prodMk Z.continuous)⟩
  have hc : Continuous output := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact F.continuous.comp (continuous_snd.prodMk continuous_eval)
  obtain ⟨δ,hδ,hδprop⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := W)) ε hε
  obtain ⟨U,hUL,hU⟩ := submodule_family_approximation L hL W (min δ η) (lt_min hδ hη)
  refine ⟨U,hUL,hU.trans_le (min_le_right _ _),?_⟩
  have h := hδprop (hU.trans_le (min_le_left _ _))
  exact (ContinuousMap.dist_lt_iff hε).mp h

/-- Available scalar directions suffice for arbitrary continuous increment
families once their span is dense. The identity relation is the small-time
limit of uncontrolled evolution in the applications. -/
theorem relates_add_of_dense (S : Evolution C(P,V))
    (hid : ∀ X, S.Relates X X) (D : Set V) (hD : Dense D)
    (hdir : ∀ d ∈ D, ∀ X : C(P,V), ∀ a : C(P,ℝ),
      S.Relates X (X + a • ContinuousMap.const P d))
    (X W : C(P,V)) : S.Relates X (X+W) := by
  classical
  apply S.closed_target
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,a,ha⟩ := finite_combination_approximation D hD W ε hε
  let Z : C(P,V) := ∑ d : s, a d • ContinuousMap.const P ((d : D) : V)
  have hfinite : ∀ t : Finset s, ∀ X : C(P,V),
      S.Relates X (X + ∑ d ∈ t, a d • ContinuousMap.const P ((d : D) : V)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro X; simpa using hid X
    | @insert d t hdt ih =>
      intro X
      have hfirst := hdir ((d : D) : V) (d : D).property X (a d)
      have hsecond := ih (X + a d • ContinuousMap.const P ((d : D) : V))
      simpa only [Finset.sum_insert hdt,add_assoc] using S.trans hfirst hsecond
  refine ⟨X+Z,?_,?_⟩
  · simpa [Z] using hfinite Finset.univ X
  · simpa only [dist_add_left,dist_comm,Z] using ha

/-- Analytic inputs for a prescribed terminal time. In a PDE application
`incoming a` is the uncontrolled solution at time a, and `endpoint_mem`
concatenates that solution with the controlled last interval. These inputs
include the continuous dependence of the control coefficients on P. -/
structure TerminalFamilyData (D attainable : Set V) where
  evolution : Evolution C(P,V)
  time_pos : 0 < evolution.terminalTime
  incoming : ℝ → C(P,V)
  incoming_continuous : ContinuousAt incoming evolution.terminalTime
  idle : ∀ X, evolution.Relates X X
  directions : ∀ d ∈ D, ∀ X : C(P,V), ∀ a : C(P,ℝ),
    evolution.Relates X (X + a • ContinuousMap.const P d)
  endpoint_mem : ∀ a U, 0 ≤ a → a < evolution.terminalTime →
    evolution.reaches a evolution.terminalTime (incoming a) U →
    ∀ p, U p ∈ attainable

/-- Dense direction families yield continuous attainable approximations
at the prescribed terminal time, with the original initial condition
encoded by `endpoint_mem`. -/
theorem TerminalFamilyData.approximate {D attainable : Set V}
    (data : TerminalFamilyData (P := P) D attainable) (hD : Dense D)
    (Z : C(P,V)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : C(P,V), (∀ p, U p ∈ attainable) ∧ (∀ p, ‖U p-Z p‖ < ε) := by
  let X := data.incoming data.evolution.terminalTime
  have hrel : data.evolution.Relates X Z := by
    simpa only [add_sub_cancel] using relates_add_of_dense data.evolution data.idle
      D hD data.directions X (Z-X)
  obtain ⟨a,ha,haT,_,U,hU,hclose⟩ := data.evolution.last_interval data.time_pos
    data.incoming data.incoming_continuous hrel ε hε 1 zero_lt_one
  refine ⟨U,data.endpoint_mem a U ha haT hU,?_⟩
  intro p
  have h := (ContinuousMap.dist_lt_iff hε).mp hclose p
  simpa only [dist_eq_norm] using h

end CompactFamilies
end ControlFoundations.Families
