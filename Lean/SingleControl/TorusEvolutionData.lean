module
public import SingleControl.TorusEvolutionJoint

/-! # Stability for arbitrary physical force representatives -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

variable {k : ℕ} {l L : ℝ}
variable {x : L2} {f u : ℝ → L2} {y : ℕ → L2} {g v : ℕ → ℝ → L2}

def promote (hv : Velocity x) (hk : MemHs k x) : Strong k :=
  ⟨⟨x,(SobolevNorm.memHs_iff_subspace _ _).mp hk⟩,hv⟩

theorem promote_tendsto {hx : Velocity x} {hk : MemHs k x} {hy : ∀ n, Velocity (y n)}
    {hy' : ∀ n, MemHs k (y n)} (h : Tendsto (fun n => hsNorm k (y n - x)) atTop (𝓝 0)) :
    Tendsto (fun n => promote (hy n) (hy' n)) atTop (𝓝 (promote hx hk)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos period_pos hε))] with n hn
  change hsNorm k (forget k (promote (hy n) (hy' n)).val - forget k (promote hx hk).val) < _ at hn
  rw [hs_dist] at hn
  exact (mul_lt_mul_iff_right₀ period_pos).mp hn

theorem force_tendsto {F : Load k T} {G : ℕ → Load k T}
    (hf : force F =ᵐ[volume.restrict (Icc 0 T)] f)
    (hg : ∀ n, force (G n) =ᵐ[volume.restrict (Icc 0 T)] g n)
    (h : Tendsto (fun n => ∫ t in Icc 0 T, hsNorm k (g n t - f t)^2) atTop (𝓝 0)) :
    Tendsto G atTop (𝓝 F) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := mul_pos (sq_pos_of_pos period_pos) (sq_pos_of_pos hε)
  filter_upwards [h.eventually (gt_mem_nhds hp)] with n hn
  change (∫ t in Icc 0 T, hsNorm k (g n t - f t)^2) < _ at hn
  rw [path_error (F := (G n).val) (G := F.val) (hg n) hf] at hn
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp
    ((mul_lt_mul_iff_right₀ (sq_pos_of_pos period_pos)).mp hn)

theorem Reads.solution {U : ℝ → L2} {w : Trace j b T} {z : Gradient j b T}
    {F : Load (m-1) T} (hr : Reads U w z) (hm : 1 ≤ m) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 ≤ b) (hd : Data m T x f) (hu : Solution ν T x f u)
    (hf : force F =ᵐ[volume.restrict (Icc 0 T)] f)
    (hU : Solution ν T x (force F) U) : Reads u w z := by
  have hs : Solution ν T x f U := ForceProjection.solution_congr
    (hf.mono fun _ h => congrArg ForceProjection.project h) hU
  have he := ((lemma_A_1_ii_and_A_2 hm hν hT hd).2 U hs).1 u hu
  refine ⟨fun t => (hr.value t).trans (he (Icc_subset_Icc_left hb t.property)),?_⟩
  exact hr.gradient.trans ((ae_restrict_mem measurableSet_Icc).mono
    fun _ ht => he (Icc_subset_Icc_left hb ht))

theorem varying_stability {μ : ℕ → ℝ}
    (hm : 1 ≤ m) (hj : j ≤ m) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hs : 0 < b ∨ k = j) (hl : 0 < l) (hν : ν ∈ Icc l L)
    (hμ : ∀ n, μ n ∈ Icc l L) (hμν : Tendsto μ atTop (𝓝 ν))
    (hk : MemHs k x) (hd : Data m T x f) (hu : Solution ν T x f u)
    (hD : ∀ n, Data m T (y n) (g n)) (hv : ∀ n, Solution (μ n) T (y n) (g n) (v n))
    (hy : ∀ n, MemHs k (y n)) (hyx : Tendsto (fun n => hsNorm k (y n - x)) atTop (𝓝 0))
    (hgf : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (g n t - f t)^2) atTop (𝓝 0)) :
    Stable j b T v u := by
  obtain ⟨F,hF⟩ := load_exists hd.2.1 hd.2.2
  choose G hG using fun n => load_exists (hD n).2.1 (hD n).2.2
  let p : Parameters k m l L T := (promote hd.1 hk,⟨ν,hν⟩,F)
  let q : ℕ → Parameters k m l L T := fun n => (promote (hD n).1 (hy n),⟨μ n,hμ n⟩,G n)
  have ht : Tendsto q atTop (𝓝 p) := (promote_tendsto hyx).prodMk_nhds
    ((tendsto_subtype_rng.mpr hμν).prodMk_nhds (force_tendsto hF hG hgf))
  obtain ⟨U,W,Z,hW,hZ,h⟩ := trajectories (P := Parameters k m l L T) hm hj hT hb hs hl
    (hν.1.trans hν.2) (continuous_subtype_val.comp continuous_snd.fst)
    (fun p => p.2.1.property) continuous_fst continuous_snd.snd
  have hr : Reads u (W p) (Z p) := (h p).1.solution hm (hl.trans_le hν.1) hT hb.1
    hd hu hF (h p).2
  have hr' (n : ℕ) : Reads (v n) (W (q n)) (Z (q n)) := (h (q n)).1.solution hm
    (hl.trans_le (hμ n).1) hT hb.1 (hD n) (hv n) (hG n) (h (q n)).2
  exact paths_stability hr hr' ((hW.tendsto p).comp ht) ((hZ.tendsto p).comp ht)

end SingleControl.TorusEvolution
