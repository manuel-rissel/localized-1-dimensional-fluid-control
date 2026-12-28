module
public import SingleControl.JointExtensionPartition
public import SingleControl.CalibrationTracks
public import SingleControl.ListMasks
public import SingleControl.ClockJoint

/-! # Alternating coefficients and convergence of their primitives -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}

open SingleControl.Pulse.Cartesian SingleControl.Calibration
variable {M : ℝ}


structure Weight (T M : ℝ) (q : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (q k)
  bound : ∀ k t, |q k t| ≤ M
  tests : ∀ D : ℝ → ℝ, Continuous D → ∀ t ∈ Icc 0 T,
    Tendsto (fun n => ∫ s in (0:ℝ)..t, q n s * D s) atTop (𝓝 (∫ s in (0:ℝ)..t, D s))

theorem weights (ht : 0 < T) :
    ∃ q r M, Weight T M q ∧ Weight T M r ∧
      ∀ k, Disjoint (tsupport (q k)) (tsupport (r k)) := by
  obtain ⟨q,r,M,hs,hb,he,hq,hr⟩ := SingleControl.Joint.two_masks ht
  exact ⟨q,r,M,⟨fun k => (hs k).1,fun k t => (hb k t).1,hq⟩,
    ⟨fun k => (hs k).2,fun k t => (hb k t).2,hr⟩,he⟩

variable {q : ℕ → ℝ → ℝ}

theorem Weight.nonneg (h : Weight T M q) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bound 0 0)

theorem Weight.primitive (h : Weight T M q)
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ m, Continuous (u m)) (hv : Continuous v)
    (hh : TendstoUniformlyOn u v atTop (Icc 0 T))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun m => Pulse.primitive (u m * q (σ m)) t) atTop (𝓝 (Pulse.primitive v t)) := by
  have hM := h.nonneg
  let R := fun m => ∫ s in (0:ℝ)..t, q (σ m) s * (u m s - v s)
  have hr : Tendsto R atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / (M*|t|+1)
    have hd : 0 < d := by unfold d; positivity
    have he : M*d*|t| < ε := by
      have hh' := div_mul_cancel₀ ε (by positivity : M*|t|+1 ≠ 0)
      change d * (M*|t|+1) = ε at hh'
      linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh d hd] with m hm
    rw [dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*d) ?_) ?_
    · intro s hs
      rw [uIoc_of_le ht.1] at hs
      rw [norm_mul]
      have he' := hm s (show s ∈ Icc 0 T from ⟨hs.1.le,hs.2.trans ht.2⟩)
      rw [dist_comm,dist_eq_norm] at he'
      exact mul_le_mul (h.bound _ _) he'.le (norm_nonneg _) hM
    · simpa only [sub_zero] using he
  have hres := hr.add ((h.tests v hv t ht).comp hσ)
  rw [zero_add] at hres
  refine hres.congr ?_
  intro m
  have hc := (h.smooth (σ m)).continuous
  change R m + (∫ s in (0:ℝ)..t, q (σ m) s * v s) = _
  unfold R
  refine (intervalIntegral.integral_add (μ := volume)
    ((hc.mul ((hu m).sub hv)).intervalIntegrable 0 t)
    ((hc.mul hv).intervalIntegrable 0 t)).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring

theorem tracks_many (hd : ∀ j, Cone.Background T T I (D j)) :
    Tracks (fun (u : ℕ → K × L) v => ∀ j,
      TendstoUniformlyOn (fun m => D j (u m).2) (D j v.2) atTop (Icc 0 T)) := by
  have h (S : Finset (Fin n)) : Tracks (fun (u : ℕ → K × L) v => ∀ j ∈ S,
      TendstoUniformlyOn (fun m => D j (u m).2) (D j v.2) atTop (Icc 0 T)) := by
    induction S using Finset.induction_on with
    | empty => exact (Tracks.image (continuous_const (y := (0 : ℝ)))).mono fun _ _ _ => by simp
    | @insert j S _ ih =>
      apply ((tracks_controls (K := K) (hd j) 0 T).and ih).mono
      intro u v hh i hi
      rcases Finset.mem_insert.mp hi with rfl | h'
      · exact hh.1
      · exact hh.2 i h'
  exact (h Finset.univ).mono fun _ _ h j => h j (Finset.mem_univ _)


end SingleControl.Reflection.Joint
