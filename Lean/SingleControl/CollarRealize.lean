module

public import SingleControl.CollarBand
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pushing a periodic smooth profile through the signed collar
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

open SingleControl.Cone.Rough

variable {L δ R r : ℝ} {Ω E : Set Plane} {f : Frame L} {F : Plane → ℝ}
  {s d : ℝ}

def realize (f : Frame L) (R : ℝ) (F : Plane → ℝ) (y : Plane) : ℝ := by
  classical
  exact if h : y ∈ shell f R then F h.choose else 0

def Repeats (L : ℝ) (F : Plane → ℝ) : Prop :=
  ∀ d, Function.Periodic (fun s => F (s,d)) L

theorem Repeats.reduce (h : Repeats L F) (f : Frame L) (s d : ℝ) :
    F (toIcoMod f.length 0 s,d) = F (s,d) := by
  have he := (h d).zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  exact he.symm

namespace Band
variable (b : Band f Ω E δ R)
include b

theorem realize_chart (h : Repeats L F) (s : ℝ) (hd : |d| < R) :
    realize f R F (f.chart s d) = F (s,d) := by
  have hy : f.chart s d ∈ shell f R := ⟨(s,d),⟨mem_univ _,abs_lt.mp hd⟩,rfl⟩
  rw [realize,dite_eq_left hy]
  obtain ⟨hs,he⟩ := b.same_depth (s := hy.choose.1) (d := hy.choose.2)
    (abs_lt.mpr hy.choose_spec.1.2).le hd.le hy.choose_spec.2
  exact (h.reduce f hy.choose.1 hy.choose.2).symm.trans (by rw [hs,he,h.reduce f s d])

theorem chart_inside (s : ℝ) (hd : d ∈ Ioo 0 δ) (hR : R ≤ d) :
    f.chart s d ∉ shell f R := by
  rintro ⟨⟨u,e⟩,⟨_,he⟩,h⟩
  have hΩ := b.tube.inner s d ⟨hd.1,by linarith [hd.1,hd.2]⟩
  rw [b.regular] at hΩ
  have he' := abs_lt.mpr he
  have hp := (b.side u e he'.le).mp (show f.map (u,e) ∈ Ω by rwa [h])
  have hu : (toIcoMod f.length 0 u,e) = (toIcoMod f.length 0 s,d) :=
    b.tube.injective (show (toIcoMod f.length 0 u,e) ∈ strip L δ from
      ⟨toIcoMod_mem_Ico' _ _,hp,he.2.trans b.small⟩)
      (show (toIcoMod f.length 0 s,d) ∈ strip L δ from ⟨toIcoMod_mem_Ico' _ _,hd⟩)
      ((reduce_label f u e).trans (h.trans (reduce_label f s d).symm))
  exact he.2.not_ge (hR.trans_eq (congrArg Prod.snd hu.symm))

theorem realize_inside (h : Repeats L F) (h₀ : ∀ s d, R ≤ |d| → F (s,d) = 0)
    (s : ℝ) (hd : d ∈ Ioo 0 δ) : realize f R F (f.chart s d) = F (s,d) := by
  rcases lt_or_ge |d| R with ht|ht
  · exact b.realize_chart h s ht
  rw [realize,dite_eq_right (b.chart_inside s hd ((abs_of_pos hd.1) ▸ ht)),h₀ _ _ ht]

theorem realize_at (h : Repeats L F) (hf : ContDiff ℝ ∞ F)
    (s : ℝ) (hd : |d| < R) : ContDiffAt ℝ ∞ (realize f R F) (f.chart s d) := by
  have hF : ContDiff ℝ ∞ f.map := (f.smooth_point.comp contDiff_fst).sub
    (contDiff_snd.smul (f.smooth_normal.comp contDiff_fst))
  have hdet : (fderiv ℝ f.map (s,d)).det ≠ 0 := (f.jacobian s d).trans_ne (b.jac s d hd.le).ne'
  let A := (fderiv ℝ f.map (s,d)).toContinuousLinearEquivOfDetNeZero hdet
  have hm : HasFDerivAt f.map (A : Plane →L[ℝ] Plane) (s,d) := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ f.map (s,d) from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (f.diff _).hasFDerivAt
  have hinv := hF.contDiffAt.hasStrictFDerivAt' hm (by simp)
  refine (hf.contDiffAt.comp _ (hF.contDiffAt.to_localInverse hm (by simp))).congr_of_eventuallyEq ?_
  rw [← hinv.map_nhds_eq_of_equiv]
  apply eventually_map.mpr
  filter_upwards [hinv.eventually_left_inverse,
    (continuous_snd.abs.tendsto (s,d)).eventually (gt_mem_nhds hd)] with y hy he
  exact (b.realize_chart h y.1 (show |y.2| < R from he)).trans (congrArg F hy.symm)

end Band
end SingleControl.CollarWave
