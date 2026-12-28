module

public import Planar.InteriorProof.Rigid

/-! # Circular streams and co-rotating sums -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
open scoped Real

variable {W H : ℝ → Plane → ℝ} {A f : Plane → ℝ} {z : Plane}
  {U : ℝ → X Ω}

structure Rotating (z : Plane) (W : ℝ → Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry W)
  steady : ∀ t, Moments.selfCurl (W t) = 0
  turns : ∀ t x, HasDerivAt (fun r => planarLap (W r) x)
    (-fderiv ℝ (planarLap (W t)) x (J (x-z))) t

theorem Rotating.slices (hw : Rotating z W) (t : ℝ) : ContDiff ℝ ∞ (W t) :=
  smooth_slice hw.smooth _

theorem Rotating.add (hw : Rotating z W) (hh : Rotating z H)
    (hdis : ∀ t, Disjoint (tsupport (W t)) (tsupport (H t))) :
    Rotating z (fun t => W t + H t) := by
  refine ⟨hw.smooth.add hh.smooth,fun t => steady_plus (hw.slices _) (hh.slices _)
    (hw.steady _) (hh.steady _) (hdis t),?_⟩
  intro t x
  have he (r) := lap_plus (hw.slices r) (hh.slices r)
  simp only [he,Pi.add_apply, fderiv_add
    ((planarLap_smooth (hw.slices t)).differentiable (by simp) x)
    ((planarLap_smooth (hh.slices t)).differentiable (by simp) x),add_apply,neg_add]
  exact (hw.turns t x).add (hh.turns t x)

theorem Rotating.neg (hw : Rotating z W) : Rotating z (fun t => -W t) := by
  refine ⟨hw.smooth.neg,fun t => steady_neg (hw.slices t) (hw.steady t),?_⟩
  intro t x
  have he (r) := lap_neg (hw.slices r)
  simp only [he,Pi.neg_apply,fderiv_neg,neg_apply,neg_neg]
  have hd := (hw.turns t x).neg
  rw [neg_neg] at hd
  exact hd

theorem Rotating.orbit (hw : Rotating z W) (ha : ContDiff ℝ ∞ A)
    (hA : Moments.selfCurl A = 0)
    (hr : ∀ t x, x ∈ tsupport (W t) → RigidAt A z x)
    (hs : tsupport A ⊆ Ω) (hw' : ∀ t, tsupport (W t) ⊆ Ω)
    (hu : ∀ t, ⇑(curl Ω (U t)) =ᵐ[volume.restrict Ω] planarLap (A+W t))
    (hd : ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ s : ℝ, |s-π| < δ →
      ∀ t, Disjoint (tsupport (W (t-s))) (tsupport (W t))) :
    OrbitData Ω (fun t => A+W t) U := by
  refine ⟨(ha.comp contDiff_snd).add hw.smooth,
    fun t => (tsupport_add _ _).trans (union_subset hs (hw' t)),hu,?_,?_⟩
  · intro t x
    rw [rigid_convection ha (hw.slices t) hA (hw.steady t) (hr t)]
    simp only [lap_plus ha (hw.slices _),Pi.add_apply]
    exact (hw.turns t x).const_add _
  · obtain ⟨δ,hδ,hπ,he⟩ := hd
    refine ⟨δ,hδ,hπ,fun s hs t => ?_⟩
    rw [add_sub_add_left_eq_sub]
    exact steady_diff (hw.slices _) (hw.slices _) (hw.steady _) (hw.steady _) (he s hs t)

structure Circular (f : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  steady : Moments.selfCurl f = 0
  radial : ∀ x, fderiv ℝ (planarLap f) x (J x) = 0

theorem lap_translate (hf : ContDiff ℝ ∞ f) (z : Plane) :
    planarLap (move f z) = fun x => planarLap f (x-z) := by
  rw [Shifts.lap_eq _ (move_smooth hf z),Shifts.lap_eq _ hf]
  exact lap_shift z hf

theorem lap_translate_diff (hf : ContDiff ℝ ∞ f) (z x : Plane) :
    fderiv ℝ (planarLap (move f z)) x = fderiv ℝ (planarLap f) (x-z) := by
  rw [lap_translate hf]
  exact (((planarLap_smooth hf).differentiable (by simp) (x-z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)).fderiv

theorem Circular.rotate (hf : Circular f) {c : ℝ → Plane} (hc : ContDiff ℝ ∞ c)
    (hd : ∀ t, HasDerivAt c (J (c t-z)) t) :
    Rotating z (fun t => move f (c t)) := by
  refine ⟨hf.smooth.comp (contDiff_snd.sub (hc.comp contDiff_fst)),
    fun _ => steady_move hf.smooth hf.steady,?_⟩
  intro t x
  have h := ((planarLap_smooth hf.smooth).differentiable (by simp) (x-c t)).hasFDerivAt
    |>.comp_hasDerivAt t ((hd t).const_sub x)
  rw [map_neg] at h
  rw [lap_translate_diff hf.smooth, show J (x-z) = J (x-c t) + J (c t-z) by
    simp [J],map_add,hf.radial,zero_add]
  simp only [lap_translate hf.smooth]
  exact h

end Planar.Interior.Passage
