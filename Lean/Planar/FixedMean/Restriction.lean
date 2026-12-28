module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Moving

/-! # Restricting the return argument to a prescribed affine space

Write a velocity as a fluctuation plus the prescribed mean and an excess
constant. For the splitting estimates we must be able to use ordinary
free evolution on the whole phase space. We therefore allow either an
ordinary controlled arc or a controlled arc of the recentered datum with
the excess added back unchanged. We close these operations under finite
concatenations.

The auxiliary relation is used only in the proof. On the prescribed
affine space the excess is zero at every junction and each resulting
trajectory is reachable by the original controls. In particular the
sequential test below refers only to the original evolution.
-/
@[expose] public noncomputable section
namespace Planar.FixedMean
open Set Filter ControlFoundations.Families
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] (e : Evolution X) (P : X → X) (m : ℝ → X)

inductive Chain : ℝ → ℝ → X → X → Prop
  | ordinary {a b u v} (h : e.reaches a b u v) : Chain a b u v
  | recentered {a b u v} (h : e.reaches a b (P u + m a) v) :
      Chain a b u (v + (u - (P u + m a)))
  | join {a b c u v w} (h : Chain a b u v) (k : Chain b c v w) : Chain a c u w

def extended : Evolution X where
  terminalTime := e.terminalTime
  reaches := Chain e P m
  concatenate := Chain.join
  endpoint := by
    intro a b ha hb hab u
    obtain ⟨v,hv⟩ := e.endpoint a b ha hb hab u
    exact ⟨v,.ordinary hv⟩

theorem extend_relates {u v : X} (h : e.Relates u v) : (extended e P m).Relates u v := by
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab hl u' hu
  obtain ⟨w,hw,hw'⟩ := H a b ha hb hab hl u' hu
  exact ⟨w,.ordinary hw,hw'⟩

structure Frame : Prop where
  time : ∀ {a b u v}, e.reaches a b u v → a ≤ b
  continuous : Continuous P
  idem : ∀ v, P (P v) = P v
  path : ContinuousOn m (Icc 0 e.terminalTime)
  center : ∀ u t, P (u + m t) = P u
  invariant : ∀ {a b u v}, 0 ≤ a → b ≤ e.terminalTime → e.reaches a b u v →
    P u + m a = u → P v + m b = v

/-- The input and output are fluctuations. In particular the right endpoint
is computed after restoring the mean at the *right* time. -/
def Test (d : X) : Prop :=
  ∀ u, P u = u → ∀ a b : ℕ → ℝ,
    (∀ n, 0 ≤ a n ∧ b n ≤ e.terminalTime ∧ a n < b n) →
    Tendsto (fun n => b n - a n) atTop (𝓝 0) →
    ∀ v : ℕ → X, (∀ n, P (v n) = v n) → Tendsto v atTop (𝓝 u) →
    ∃ w : ℕ → X, (∀ n, P (w n) = w n ∧
      e.reaches (a n) (b n) (v n + m (a n)) (w n + m (b n))) ∧
      Tendsto w atTop (𝓝 (u + d))

variable {e P m}

theorem Frame.chain_time (F : Frame e P m) {a b u v} (h : Chain e P m a b u v) : a ≤ b := by
  induction h with
  | ordinary h => exact F.time h
  | recentered h => exact F.time h
  | join _ _ ih ik => exact ih.trans ik

theorem Frame.recover (F : Frame e P m) {a b u v} (h : Chain e P m a b u v)
    (ha : 0 ≤ a) (hb : b ≤ e.terminalTime) (hu : P u + m a = u) :
    e.reaches a b u v ∧ P v + m b = v := by
  induction h with
  | ordinary h => exact ⟨h,F.invariant ha hb h hu⟩
  | recentered h =>
    rw [hu] at h
    rw [hu,sub_self,add_zero]
    exact ⟨h,F.invariant ha hb h hu⟩
  | join h k ih ik =>
    obtain ⟨hr,hm⟩ := ih ha ((F.chain_time k).trans hb) hu
    obtain ⟨hs,hn⟩ := ik (ha.trans (F.chain_time h)) hb hm
    exact ⟨e.concatenate hr hs,hn⟩

theorem Frame.reaches_iff (F : Frame e P m) {a b u v} (ha : 0 ≤ a)
    (hb : b ≤ e.terminalTime) (hu : P u + m a = u) :
    (extended e P m).reaches a b u v ↔ e.reaches a b u v :=
  ⟨fun h => (F.recover h ha hb hu).1,Chain.ordinary⟩

theorem Frame.test_iff (F : Frame e P m) (d : X) :
    Test e P m d ↔ ∀ u, (extended e P m).Relates u (u+d) := by
  constructor
  · intro h u
    apply Evolution.relates_of_sequential
    intro a b hab ht v hv
    have hv' : Tendsto (fun n => P (v n)) atTop (𝓝 (P u)) :=
      (F.continuous.tendsto _).comp hv
    obtain ⟨w,hw,hw'⟩ := h (P u) (F.idem u) a b hab ht _ (fun n => F.idem (v n)) hv'
    refine ⟨fun n => w n + m (b n) + (v n - (P (v n) + m (a n))),
      fun n => .recentered (hw n).2,?_⟩
    have hi := increment_tendsto e F.path hab ht
    have H := (hw'.add (hv.sub hv')).add hi
    rw [show P u + d + (u - P u) + 0 = u + d by abel] at H
    exact H.congr' (Eventually.of_forall fun _ => by abel_nf)
  · intro h u _ a b hab ht v hp hv
    have hm := moving_relates (extended e P m) F.path h u
    obtain ⟨w,hw,hw'⟩ := Evolution.sequential_of_relates _ hm a b hab ht v hv
    refine ⟨w,?_,hw'⟩
    intro n
    have hstart : P (v n + m (a n)) + m (a n) = v n + m (a n) := by
      rw [F.center,hp]
    obtain ⟨hr,he⟩ := F.recover (hw n) (hab n).1 (hab n).2.1 hstart
    refine ⟨?_,hr⟩
    rw [F.center] at he
    exact add_right_cancel he

end Planar.FixedMean
