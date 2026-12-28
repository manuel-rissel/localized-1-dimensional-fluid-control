module
public import SingleControl.PulseL2Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # The passive packet with independent forcing on the wall -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
variable {L δ e ρ B C H₀ h : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {b : ℝ → ℝ} {u : Flow}

/-- Both amplitudes are measured on the diffusive time scale. The source can vary
arbitrarily along the boundary and need have no relation to the drift signal. -/
structure Source (A : Set Plane) (Y : Plane → Plane) (B ρ e : ℝ)
    (b : ℝ → ℝ) (u : Flow) : Prop where
  flow : ClassicalFlow A Y b e ρ u
  drift : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B
  wall : ∀ t ∈ Icc (e-ρ^2) e, ∀ x ∈ frontier A, |u t x| ≤ B/ρ

theorem Source.mono (s : Source A Y B ρ e b u) (hr : 0 < ρ) (h : B ≤ C) :
    Source A Y C ρ e b u :=
  ⟨s.flow,fun t ht => (s.drift t ht).trans h,
    fun t ht x hx => (s.wall t ht x hx).trans (div_le_div_of_nonneg_right h hr.le)⟩

theorem Source.cylinder (s : Source A Y B ρ e b u) (T : Tube f A E δ)
    (hr : ρ ∈ Ioo 0 δ) (hB : 0 ≤ B) (hY : ContDiff ℝ ∞ Y)
    (h : ∀ x, ∀ d ∈ Icc 0 (2*δ), f.total Y x d ≤ B) :
    Passive (scaled (f.pull u) e ρ) (2*(δ/ρ)) L (B+B^2) := by
  have hρ := hr.1
  have h₁ := hr.2.le.trans T.small
  have ha (q) (hq : q ∈ Icc (0:ℝ) 1) (x y) (hy : y ∈ Icc 0 (2*(δ/ρ))) :
      |scaled (f.pull u) e ρ q x y| ≤ B+B^2 := by
    have hx := s.flow.bound T.compact (by positivity) s.wall (time_mem e ρ hq)
      (T.chart_mem x (depth_mem hρ hy))
    rw [scaled,Frame.pull,abs_mul,abs_of_pos hρ,mul_comm]
    exact ((le_div_iff₀ hρ).mp hx).trans (le_add_of_nonneg_right (sq_nonneg B))
  have hn : 0 ≤ 2*(δ/ρ) := by have := T.depth; positivity
  refine ⟨f.length,by positivity,⟨?_,?_⟩,?_,fun q hq x => ha q hq x _ ⟨le_rfl,hn⟩,
    fun q hq x => ha q hq x _ ⟨hn,le_rfl⟩,?_⟩
  · let p := fun w : ℝ × ℝ × ℝ => (clock e ρ w.1,f.chart w.2.1 (ρ*w.2.2))
    have hp : Continuous p := by unfold p clock Frame.chart; fun_prop
    exact continuousOn_const.mul (s.flow.cont.comp hp.continuousOn
      (fun _ hw => ⟨time_mem e ρ hw.1,T.chart_mem _ (depth_mem hρ hw.2.2)⟩))
  · intro q _ y _ x
    simp only [scaled,Frame.pull,f.add_period]
  · intro x y hy
    rw [scaled,Frame.pull,show clock e ρ 0 = e-ρ^2 by unfold clock; ring,
      s.flow.init _ (T.chart_mem _ (depth_mem hρ hy)),mul_zero]
  · intro q hq x y hy
    have ht : clock e ρ q ∈ Ioo (e-ρ^2) e := by
      unfold clock
      constructor <;> nlinarith [mul_pos (sq_pos_of_pos hρ) hq.1,
        mul_neg_of_pos_of_neg (sq_pos_of_pos hρ) (sub_neg.mpr hq.2)]
    have hd : ρ*y ∈ Ioo 0 (2*δ) := by
      have hh := hy.2
      rw [← mul_div_assoc] at hh
      exact ⟨mul_pos hρ hy.1,(mul_comm _ _).trans_lt ((lt_div_iff₀ hρ).mp hh)⟩
    have hin := fun x => fun d => fun hd : d ∈ Ioo 0 (2*δ) =>
      T.inner x d (Ioo_subset_Ioc_self hd)
    let g := f.geometry hY h
    have hg := g.coeff hρ h₁ hB (s.drift q (Ioo_subset_Icc_self hq)) x hy
    have hj := f.coordinate_equation s.flow hin ht x hd (T.regular x _ (Ioo_subset_Icc_self hd))
    rw [clock_phase e q hρ] at hj
    refine ⟨(f.jet s.flow hin ht x hd).scaled hρ,_,g.β b ρ q x y,_,hg.nn,hg.drift,?_⟩
    rw [Jet.scaled_res]
    exact mul_eq_zero_of_right _ hj

end SingleControl.ImpulseGeneral
