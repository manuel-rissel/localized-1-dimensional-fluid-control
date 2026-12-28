module
public import SingleControl.CalibrationMeshLimit
public import SingleControl.CalibrationAmplitude

/-! # Identification of the full finite-list limit load -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {ι : Type} [Fintype ι] {z : ι → Cone.Rough.BoundaryData c} {e : ι → Wall L}
  {r : ι → Lp ℝ 2 (time T)} {β : ι → ℝ → ℝ}

omit [Fintype ι] in
/-- The chosen window is fixed before taking the mesh limit. -/
theorem list_amplitudes (T a b : ℝ) (hc : ∀ i, Continuous (β i)) :
    ∃ r : ι → Lp ℝ 2 (time T), ∀ i, ⇑(r i) =ᵐ[time T] (Ioc a b).indicator (β i) := by
  choose w hw using fun i => amplitude_exists T (hc i)
  have hh (i : ι) := ((Lp.memLp (w i)).ae_eq (hw i)).indicator
    (s := Ioc a b) measurableSet_Ioc
  exact ⟨fun i => (hh i).toLp _,fun i => (hh i).coeFn_toLp⟩

def listLoad (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (z : ι → Cone.Rough.BoundaryData c) (e : ι → Wall L) (r : ι → Lp ℝ 2 (time T)) :=
  ∑ i, (targetLoad dom (scaled (z i) (r i)) + errorLoad tube dom (e i) (r i))

omit [Fintype ι] in
private theorem list_scaled (hr : ∀ i, ⇑(r i) =ᵐ[time T] (Ioc a b).indicator (β i))
    (z : ι → Cone.Rough.BoundaryData c) (i : ι) :
    ⇑(scaled (z i) (r i)) =ᵐ[time T] (Ioc a b).indicator (fun t => β i t • z i) := by
  filter_upwards [scaled_eq (z i) (r i),hr i] with t ht he
  rw [ht,he]
  by_cases h : t ∈ Ioc a b <;> simp [h]

theorem listLoad_inactive (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (z : ι → Cone.Rough.BoundaryData c) (e : ι → Wall L)
    (hr : ∀ i, ⇑(r i) =ᵐ[time T] (Ioc a b).indicator (β i)) :
    ∀ᵐ t ∂time T, t ∉ Ioc a b → listLoad tube dom z e r t = 0 := by
  unfold listLoad
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => targetLoad dom (scaled (z i) (r i)) + errorLoad tube dom (e i) (r i)),
    ae_all_iff.mpr fun i => target_inactive tube dom (e i) (hr i) (list_scaled hr z i)]
    with t ht he
  intro h
  rw [ht,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => he i h

theorem listLoad_rate (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (z : ι → Cone.Rough.BoundaryData c) (e : ι → Wall L)
    (hr : ∀ i, ⇑(r i) =ᵐ[time T] (Ioc a b).indicator (β i)) (w : X (interior A)) :
    ∀ᵐ t ∂time T, listLoad tube dom z e r t w =
      (Ioc a b).indicator (fun t => ∑ i, β i t *
        (functional dom (z i) (curl (interior A) w) + wallLoad tube dom (e i) (curl (interior A) w))) t := by
  unfold listLoad
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => targetLoad dom (scaled (z i) (r i)) + errorLoad tube dom (e i) (r i)),
    ae_all_iff.mpr fun i => target_rate tube dom (e i) (β i) (hr i) (list_scaled hr z i) w]
    with t ht he
  rw [ht,Finset.sum_apply,sum_apply]
  by_cases h : t ∈ Ioc a b <;> simp only [he,indicator_of_mem,h,indicator_of_notMem,not_false_eq_true,
    Finset.sum_const_zero]

end SingleControl.Calibration
