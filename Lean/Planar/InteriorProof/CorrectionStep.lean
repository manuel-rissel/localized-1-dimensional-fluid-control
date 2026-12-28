module

public import Planar.InteriorProof.WeightedBound

/-! # Contraction of the weighted linearized residual -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] {S ν a E : ℝ} {dom : Domain Ω Γ}
  {Y : Motion Ω} {Z W : Curve Ω K}

def linError (ν : ℝ) (Y : Motion Ω) (Z : Curve Ω K) (x : ℝ × K) :=
  defect ν (Y.q x.1) (Z.q x) (Z.r x)

theorem linError_continuous (ν : ℝ) (Y : Motion Ω) (Z : Curve Ω K) :
    Continuous (linError ν Y Z) := by
  have hy : Continuous (fun x : ℝ × K => Y.q x.1) := Y.cont.comp continuous_fst
  exact (((continuous_const (y := ν)).smul hy.snd.snd.snd).sub
    ((hy.snd.snd.fst.clm_apply Z.cont.fst).add
      (Z.cont.snd.snd.fst.clm_apply hy.fst))).sub Z.slope

def Within (ν : ℝ) (Y : Motion Ω) (Z : Curve Ω K) (S B E : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ k, weight B S t * ‖linError ν Y Z (t,k)‖ ≤ E

theorem linError_add (ν : ℝ) (Y : Motion Ω) (Z W : Curve Ω K) (x : ℝ × K) :
    linError ν Y (plus Z W) x = -(material Y W x - linError ν Y Z x) -
      (Y.q x.1).2.2.1 (W.q x).1 := by
  simp only [linError, plus, defect, linearized, Prod.fst_add, Prod.snd_add,
    map_add, add_apply,material]
  abel

theorem scale_error {B : ℝ} (hB : 0 < B) (hE : 0 < E)
    (hz : Within ν Y Z S B E)
    (he : ∀ t ∈ Icc 0 S, ∀ k, ‖material Y W (t,k) - linError ν Y Z (t,k)‖ ≤ E/4)
    {u : ℝ} (hu : u ∈ Icc 0 S) (k : K) :
    weight B S u * ‖material Y W (u,k) - linError ν Y Z (u,k)‖ ≤ E/4 ∧
    weight B S u * ‖material Y W (u,k)‖ ≤ 2*E := by
  have hp := weight_pos B S u
  have h₁ := (mul_le_mul_of_nonneg_left (he u hu k) hp.le).trans
    (mul_le_of_le_one_left (by positivity) (weight_le_one hB hu.2))
  refine ⟨h₁,?_⟩
  have h₂ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (material Y W (u,k))
    (linError ν Y Z (u,k))) hp.le
  rw [mul_add] at h₂
  exact h₂.trans ((add_le_add h₁ (hz u hu k)).trans (by linarith))

theorem smaller (ha : 0 < a) (hbound : BoundedBy Y 0 S a) (hE : 0 < E)
    (hz : Within ν Y Z S (8*a) E)
    (hw : Good dom S W) (hend : ∀ k, (W.q (S,k)).1 = 0)
    (he : ∀ t ∈ Icc 0 S, ∀ k, ‖material Y W (t,k) - linError ν Y Z (t,k)‖ ≤ E/4) :
    Within ν Y (plus Z W) S (8*a) (E/2) := by
  have hB : 0 < 8*a := by positivity
  have h {u : ℝ} (hu : u ∈ Icc 0 S) (k : K) := scale_error hB hE hz he hu k
  intro t ht k
  have hp := weight_pos (8*a) S t
  have hq := weighted_material hB (by positivity : 0 ≤ 2*E) hw hend
    (fun t ht k => (h ht k).2) ht k
  have hy : ‖(Y.q t).2.2.1‖ ≤ a := by linarith [hbound t ht, norm_nonneg (Y.q t).2.2.1]
  have hc : weight (8*a) S t * ‖(Y.q t).2.2.1 (W.q (t,k)).1‖ ≤ E/4 := by
    refine (mul_le_mul_of_nonneg_left ((Y.q t).2.2.1.le_opNorm _) hp.le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_
    linarith
  rw [linError_add]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le).trans ?_
  rw [mul_add,norm_neg]
  exact (add_le_add (h ht k).1 hc).trans (by linarith)

variable [CompactSpace K]

theorem improve (hp : Rich dom Y S) (ha : 0 < a) (hbound : BoundedBy Y 0 S a) (hE : 0 < E)
    (hg : Good dom S Z) (hz : Within ν Y Z S (8*a) E) :
    ∃ U : Curve Ω K, Good dom S U ∧ (∀ k, (U.q (S,k)).1 = (Z.q (S,k)).1) ∧
      Within ν Y U S (8*a) (E/2) := by
  obtain ⟨W,hw,hend,he⟩ := hp.primitive (linError_continuous ν Y Z) (by positivity : 0 < E / 4)
  refine ⟨plus Z W,hg.plus hw,?_, smaller ha hbound hE hz hw hend he⟩
  intro k
  change (Z.q (S,k)).1 + (W.q (S,k)).1 = _
  rw [hend,add_zero]

end Planar.Interior.Passage
