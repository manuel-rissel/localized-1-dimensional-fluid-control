module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.SeedComparison

/-! # Accumulation of residuals across the matched jumps of the pulse program -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] {E : Submodule ℝ (X Ω)} {z : X Ω} {b s D R : ℝ} {L M : C(K,X Ω)}

/-- A reference motion recorded at the jump times. Free segments carry
local squared-error bounds in vorticity. The last two indices sum the
exponents and squared residuals, respectively. -/
inductive Schedule (ν : ℝ) (F : ℝ → H Ω) (E : Submodule ℝ (X Ω)) :
    ℝ → C(K,X Ω) → ℝ → C(K,X Ω) → ℝ → ℝ → Prop
| start (b : ℝ) (L : C(K,X Ω)) : Schedule ν F E b L b L 0 0
| jump {b s D R : ℝ} {L M : C(K,X Ω)} (p : Schedule ν F E b L s M D R)
    {z : X Ω} (hz : z ∈ E) (A : C(K,ℝ)) :
    Schedule ν F E b L s (M + A • ContinuousMap.const K z) D R
| free {b s t D R d r : ℝ} {L M N : C(K,X Ω)} (p : Schedule ν F E b L s M D R)
    (hst : s < t) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h : ∀ k : K, ∀ u v, Advance ν F s t u v →
      dist (curl Ω v) (curl Ω (N k)) ^ 2 ≤ Real.exp d *
        (dist (curl Ω u) (curl Ω (M k)) ^ 2 + r)) :
    Schedule ν F E b L t N (D+d) (R+r)

theorem Schedule.bounds (p : Schedule ν F E b L T M D R) : b ≤ T ∧ 0 ≤ D ∧ 0 ≤ R := by
  induction p with
  | start => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | jump _ _ _ ih => exact ih
  | free _ h hd hr _ ih => exact ⟨ih.1.trans h.le,add_nonneg ih.2.1 hd,add_nonneg ih.2.2 hr⟩

/-- Simultaneously construct all free legs and prove the squared-error
bound. A matched jump costs nothing in either sum. -/
theorem Schedule.track (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hf : MemLp F 2 τ) (p : Schedule ν F E b L T M D R) (V : C(K,X Ω)) :
    ∃ W, Program ν F E b V T W ∧ ∀ k : K,
      dist (curl Ω (W k)) (curl Ω (M k)) ^ 2 ≤ Real.exp D *
        (dist (curl Ω (V k)) (curl Ω (L k)) ^ 2 + R) := by
  induction p with
  | start => exact ⟨V,.refl _ _,by simp⟩
  | jump _ hz A ih =>
    obtain ⟨W,q,h⟩ := ih hf
    refine ⟨_,q.jump hz A,fun k => ?_⟩
    simp only [ContinuousMap.add_apply,map_add,dist_add_right]
    exact h k
  | @free s t D R d r L M N p hst hd hr h ih =>
    obtain ⟨W,q,hW⟩ := ih (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hst.le)))
    obtain ⟨S,hS⟩ := continuous_advance dom hν (hb.trans_le p.bounds.1) hst hf
    have ha : ∀ k, Advance ν F s t (W k) ((S.comp W) k) := fun k => (hS _ _).mpr rfl
    refine ⟨_,q.free hst ha,fun k => (h k _ _ (ha k)).trans ?_⟩
    rw [add_comm D d,Real.exp_add,mul_assoc,← add_assoc _ R r,mul_add (Real.exp D)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hW k) (le_mul_of_one_le_left hr (Real.one_le_exp p.bounds.2.1))) (Real.exp_pos d).le


/-- Required local comparison data on the two passages, in the form
needed for the residual to vanish and the exponent to stay bounded. -/
def SmallResidual (w z : X Ω) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (A : C(K,ℝ)),
  ∃ C : ℝ, 0 < C ∧ ∀ L : C(K,X Ω), FiniteCurls L → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ b : ℝ in 𝓝[<] T, ∃ D R : ℝ,
    Schedule ν F (universal w) b L T (L + A • ContinuousMap.const K z) D R ∧
    Real.exp D ≤ C^2 ∧ R ≤ ε^2

private theorem unsquare {u v ε C D R : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hε : 0 < ε) (hC : 0 < C) (hd : Real.exp D ≤ C^2) (hr : R ≤ ε^2)
    (h : u^2 ≤ Real.exp D * (v^2 + R)) : u ≤ C * (v + ε) := by
  apply (sq_le_sq₀ hu (by positivity : 0 ≤ C * (v + ε))).mp
  rw [mul_pow]
  exact h.trans ((mul_le_mul_of_nonneg_left
    (show v^2 + R ≤ (v + ε)^2 by nlinarith) (Real.exp_pos D).le).trans
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))

private theorem bound {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E →L[ℝ] G) (x y : E) :
    dist (f x) (f y) ≤ (‖f‖ + 1) * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (f.le_opNorm _).trans (by gcongr; linarith)

theorem SmallResidual.comparison {w : X Ω} (dom : Domain Ω Γ) (hs : SmallResidual w z) :
    Comparison w z := by
  intro ν T hν hT F hf K _ _ A
  obtain ⟨C,hC,h⟩ := hs ν T hν hT F hf K A
  let B := (reconstruction dom.curl_bijective).toContinuousLinearMap
  let p := ‖B‖ + 1
  let q := ‖curl Ω‖ + 1
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  refine ⟨p*C*q,by positivity,?_⟩
  intro L hl ε hε
  let δ := ε / (p*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : p*C*δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [h L hl δ hδ,(eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds]
    with b hb hb₀ V
  obtain ⟨D,R,r,hd,hr⟩ := hb
  obtain ⟨W,a,he⟩ := r.track dom hν hb₀ hf V
  refine ⟨W,a,?_⟩
  rw [dist_comm]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro k
  let M := L + A • ContinuousMap.const K z
  have hu := unsquare (dist_nonneg) (dist_nonneg) hδ hC hd hr (he k)
  have hc : dist (curl Ω (V k)) (curl Ω (L k)) ≤ q * dist V L :=
    (bound (curl Ω) _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousMap.dist_apply_le_dist k) hq.le)
  have ht : dist (W k) (M k) ≤ p * dist (curl Ω (W k)) (curl Ω (M k)) := by
    simpa [B,p] using bound B (curl Ω (W k)) (curl Ω (M k))
  refine ht.trans ((mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hc δ) hC.le)) hp.le).trans ?_)
  exact le_of_eq (by linarith)

/-- Smooth-curl preservation, integral preservation and the local
comparison construction suffice for stability of the common space. -/
theorem stable_of_residual {w : X Ω} (dom : Domain Ω Γ) (R : Returns.Rule (X Ω))
    (h : ∀ a b f U, R a b f U → a ∈ space dom w → b ∈ space dom w → f ∈ space dom w →
      ∀ z ∈ core dom w, SmallResidual w (U z) ∧
        curl Ω (U z) ∈ TestSpace Ω ∧ circulation (U z) = circulation z) :
    Returns.Stable R (space dom w) := by
  apply stable_of_core dom R
  intro a b f U hr ha hb hf z hz
  obtain ⟨hs,ht,he⟩ := h a b f U hr ha hb hf z hz
  exact ⟨universal_of_comparison dom (hs.comparison dom),ht,he.trans hz.2.2⟩

end Planar.Interior.Seed
