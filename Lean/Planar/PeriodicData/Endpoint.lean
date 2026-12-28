module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusData
public import Planar.Extras.TorusJoint

/-! # The torus propagator from energy to the physical strong space -/

@[expose] public noncomputable section
namespace Planar.PeriodicData
open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open ControlFoundations.SobolevObservations (forget)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

variable {m j : ℕ} {ν T s t b : ℝ} {f g : ℝ → L2}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {P : Type*} [MetricSpace P] {x : P → L2} {F : P → ℝ → L2}

abbrev Energy := {x : L2 // Velocity x}
abbrev Strong (j : ℕ) := {x : SobolevObservations.H j // Velocity x.val}

/-- Sequential form of continuity in the L²-in-time norm of the
physical order m−1 force. -/
def ContinuousForce (m : ℕ) (T : ℝ) (F : P → ℝ → L2) : Prop :=
  ∀ p : P, ∀ a : ℕ → P, Tendsto a atTop (𝓝 p) →
    Tendsto (fun n => ∫ t in Icc 0 T, hsNorm (m-1) (F (a n) t - F p t)^2) atTop (𝓝 0)

theorem stable_limit {v : ℕ → ℝ → L2} {u : ℝ → L2}
    (h : Stable j b T v u) {a : ℕ → Strong j} {x : Strong j}
    (ht : t ∈ Icc b T) (ha : ∀ n, (a n).val.val = v n t)
    (hx : x.val.val = u t) : Tendsto a atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.1 (period*ε) (mul_pos period_pos hε)] with n hn
  have he := hn t ht
  rw [← ha,← hx] at he
  change hsNorm j (forget j (a n).val - forget j x.val) < _ at he
  rw [← map_sub,SobolevObservations.hsNorm_eq] at he
  change dist (a n).val x.val < ε
  rw [dist_eq_norm]
  exact (mul_lt_mul_iff_right₀ period_pos).mp he

/-- A continuous map with values in the physical Hʲ space at every
fixed positive time. Both the force and the initial velocity can vary. -/
theorem endpoint (hj : 1 ≤ j) (hm : j ≤ m) (hν : 0 < ν) (hb : 0 < b) (hT : b ≤ T)
    (h : ∀ p, Data m T (x p) (F p)) (hx : Continuous x) (hF : ContinuousForce m T F) :
    ∃ A : C(P,Strong j), ∀ p, (∃ u, Solution ν T (x p) (F p) u) ∧
      ∀ u, Solution ν T (x p) (F p) u → (A p).val.val = u b := by
  have hs (p : P) := lemma_A_1_ii_and_A_2 (hj.trans hm) hν (hb.trans_le hT) (h p)
  choose u hu using fun p => (hs p).1
  have ht : b ∈ Icc 0 T := ⟨hb.le,hT⟩
  have hm' (p : P) := (((hs p).2 _ (hu p)).2.1 j hj hm b ht (Or.inl hb)).mem
    (left_mem_Icc.mpr hT)
  choose a ha using fun p => (SobolevNorm.memHs_iff j _).mp (hm' p)
  let A (p : P) : Strong j := ⟨a p,by rw [ha]; exact (hu p).solenoidal b ht⟩
  have hc : Continuous A := by
    apply continuous_iff_seqContinuous.mpr
    intro y p hy
    have he := ((hs p).2 _ (hu p)).2.2 (x ∘ y) (F ∘ y) (u ∘ y)
      (fun n => h (y n)) (fun n => hu (y n)) ((hx.tendsto p).comp hy) (hF p y hy)
    exact stable_limit (he.2 j hj hm b ht (Or.inl hb)) (left_mem_Icc.mpr hT)
      (fun n => ha (y n)) (ha p)
  exact ⟨⟨A,hc⟩,fun p => ⟨⟨_,hu p⟩,fun v hv =>
    (ha p).trans (((hs p).2 _ (hu p)).1 v hv ht)⟩⟩

end Planar.PeriodicData
