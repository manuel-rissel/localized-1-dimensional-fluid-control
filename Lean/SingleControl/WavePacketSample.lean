module
public import SingleControl.WavePacketTrig
public import SingleControl.WavePacketCalculus
public import SingleControl.WavePacketRolle
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A single angular sampling operator for all depth jets through order two -/

@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Set Filter
open scoped Topology ContDiff

variable {H : Ham}

theorem dx_periodic (_h : Smooth H) (hp : Function.Periodic H (2 * Real.pi)) :
    Function.Periodic (dx H) (2 * Real.pi) := by
  intro x
  funext D
  exact periodic_deriv (f := fun y => H y D) (fun y => congrFun (hp y) D) x

theorem dx_tail {R : ℝ} (hz : ∀ x D, R ≤ D → H x D = 0) :
    ∀ x D, R ≤ D → dx H x D = 0 := by
  intro x D hD
  have h : (fun y => H y D) = fun _ : ℝ => (0 : ℝ) := funext fun y => hz y D hD
  simp [dx,h]

theorem row_periodic (hp : Function.Periodic H (2 * Real.pi)) (j : ℕ) :
    Function.Periodic ((dd^[j]) H) (2 * Real.pi) := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    intro x
    funext D
    rw [Function.iterate_succ_apply', dd, dd, ih x]

theorem row_tail {R : ℝ} (hz : ∀ x D, R ≤ D → H x D = 0) (j : ℕ) (x D : ℝ)
    (hD : R < D) : (dd^[j]) H x D = 0 := by
  induction j generalizing D with
  | zero => exact hz x D hD.le
  | succ j ih =>
    have he : (dd^[j]) H x =ᶠ[𝓝 D] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hD] with d hd
      exact ih d hd
    rw [Function.iterate_succ_apply', dd, he.deriv_eq]
    simp

/-- Joint continuity and periodicity suffice for a single sampler shared
by a compact auxiliary parameter and a finite vector of observations. -/
theorem sample_continuous {A : Type} [TopologicalSpace A] [CompactSpace A] {m : ℕ}
    (g : C(ℝ × A, Fin m → ℝ)) (hp : ∀ x a, g (x + 2 * Real.pi, a) = g (x, a))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (p : Fin n → ℝ → ℝ), (∀ i, Trig (p i)) ∧
      ∀ x (a : A) (j : Fin m), |g (x,a) j - ∑ i, p i x * g (s i,a) j| ≤ ε := by
  let F := g.curry
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro x
    exact ContinuousMap.ext (fun a => hp x a)
  have hn : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  obtain ⟨M,hM⟩ := (hper.compact_of_continuous hn F.continuous).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  let f (x : ℝ) (a : A × Fin m) := F x a.1 a.2
  have hm (x : ℝ) (a : A × Fin m) : |f x a| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (F x a.1) a.2).trans
      (((F x).norm_coe_le_norm a.1).trans (hM (F x) (mem_range_self x)))
  have hc (x : ℝ) (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ y in 𝓝 x, ∀ a, |f x a - f y a| ≤ δ := by
    have h : Continuous (fun y => ‖F x - F y‖) := (continuous_const.sub F.continuous).norm
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds
      (show ‖F x - F x‖ < δ by simpa using hd))] with y hy a
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((F x - F y) a.1) a.2).trans
      (((F x - F y).norm_coe_le_norm a.1).trans hy.le)
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro x
    unfold f
    rw [hper x]
  obtain ⟨n,s,p,hp',h⟩ := trig_sample f hf hc hm he
  exact ⟨n,s,p,hp',fun x a j => h x (a,j)⟩

/-- Sampling on a compact depth interval simultaneously controls the zero
tail since each sample is taken at the original depth. -/
theorem sample_rows (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (_hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (p : Fin n → ℝ → ℝ), (∀ i, Trig (p i)) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ x D : ℝ, 0 ≤ D →
        |jet 0 j H x D - ∑ i, p i x * jet 0 j H (s i) D| ≤ ε := by
  let G : C(ℝ × Icc 0 R, Fin 3 → ℝ) :=
    ⟨fun z j => jet 0 j H z.1 z.2, continuous_pi fun j =>
      (ContDiff.continuous (smooth_jet h 0 j)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hper (x : ℝ) (a : Icc 0 R) : G (x + 2 * Real.pi,a) = G (x,a) :=
    funext fun j => congrFun (row_periodic hp j x) a
  obtain ⟨n,s,p,ht,hp'⟩ := sample_continuous G hper he
  refine ⟨n,s,p,ht,fun j hj x D hD => ?_⟩
  rcases le_or_gt D R with hR | hR
  · exact hp' x ⟨D,hD,hR⟩ ⟨j,Nat.lt_succ_of_le hj⟩
  · have h0 (y : ℝ) : jet 0 j H y D = 0 := row_tail hz j y D hR
    simp [h0,he.le]

end SingleControl.WavePacket
