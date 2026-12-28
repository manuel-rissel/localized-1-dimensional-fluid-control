module
public import SingleControl.PhaseResidual
public import SingleControl.PhaseComparison

/-! # Time-dilation limit in the bounded-domain linearized flow -/

@[expose] public noncomputable section
namespace SingleControl.Phases
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open SingleControl.OrbitDifference
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P : Motion Ω} {s t c h a S ε : ℝ}
  {E : Submodule ℝ (X Ω)}

def tangent (dom : Domain Ω Γ) (Y : Motion Ω) (t : ℝ) :=
  reconstruction dom.curl_bijective (Y.r t)

def jet (dom : Domain Ω Γ) (Y : Motion Ω) (c t : ℝ) :=
  state dom (Y.q t) + (t-c) • tangent dom Y t

def value (dom : Domain Ω Γ) (Y : Motion Ω) (c t h : ℝ) :=
  reconstruction dom.curl_bijective (quotient Y c h t)

theorem value_continuous (dom : Domain Ω Γ) (Y : Motion Ω) (c t : ℝ) :
    Continuous (value dom Y c t) :=
  (reconstruction dom.curl_bijective).continuous.comp
    ((quotient_continuous Y c).comp (continuous_id.prodMk continuous_const))

theorem value_zero (dom : Domain Ω Γ) (Y : Motion Ω) (c t : ℝ) :
    value dom Y c t 0 = jet dom Y c t := by
  rw [value,quotient_zero,map_add,map_smul]
  rfl

theorem value_eq (dom : Domain Ω Γ) (Y : Motion Ω) (c t : ℝ) (hh : h ≠ 0) :
    value dom Y c t h = state dom ((family Y c h).q t) := by
  rw [value,← family_value Y c t hh]
  rfl

theorem compare (hr : Rich dom Y S) (hy : Energy.Along dom E Y 0 S)
    (hp : Preserves dom Y S E) (hs : s ∈ Icc 0 S) (hc : c ∈ Icc 0 S)
    (ha : 0 < a) (hb : BoundedBy Y 0 S a)
    (φ : X Ω →L[ℝ] ℝ) (hφ : ∀ v ∈ E, φ v = 0) (he : 0 < ε) :
    |φ (jet dom Y c S - evolution hr hs (jet dom Y c s))| ≤
      ‖φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap‖ *
      price S a * ε * (S-s) := by
  have hc' : Continuous (fun h => |φ (value dom Y c S h -
      evolution hr hs (value dom Y c s h))|) :=
    (φ.continuous.comp ((value_continuous dom Y c S).sub
      ((evolution hr hs).continuous.comp (value_continuous dom Y c s)))).abs
  rw [← value_zero,← value_zero]
  apply le_of_tendsto ((hc'.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 0)))
  filter_upwards [Ico_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num),
    (small Y c S he).filter_mono (nhdsWithin_le_nhds (s := Iio 0))] with h hh hu
  rw [value_eq _ _ _ _ hh.2.ne,value_eq _ _ _ _ hh.2.ne]
  exact terminal_bound hr hp ha hb hs φ hφ he (correctable hy hs hc hh hu)

theorem transport_jet (hr : Rich dom Y S) (hy : Energy.Along dom E Y 0 S)
    (hp : Preserves dom Y S E) (hs : s ∈ Icc 0 S) (hc : c ∈ Icc 0 S)
    (hclosed : IsClosed (E : Set (X Ω))) :
    jet dom Y c S - evolution hr hs (jet dom Y c s) ∈ E := by
  obtain ⟨a,ha,hb⟩ := exists_bound Y 0 S
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish E hclosed _).mpr
  intro φ hφ
  let M := ‖φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap‖ * price S a
  have hlim := (radius_limit.const_mul M).mul_const (S-s)
  have h := ge_of_tendsto' hlim (fun n => compare hr hy hp hs hc ha hb φ hφ (radius_pos n))
  simpa using h

end SingleControl.Phases
