module
public import SingleControl.PeriodicQuantitativeDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Smooth approximation with the physical force and arbitrary initial order -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open ControlFoundations ControlFoundations.Registry ControlFoundations.EnergyApproximation
open ControlFoundations.SobolevObservations (H forget)
open Planar.Extras.TorusData Planar.PeriodicData TorusEvolution
variable {k : ℕ} {x y : L2} {u v f g : ℝ → L2}

abbrev Model (ν T : ℝ) := Reference (ν / period ^ 2) T

def error (j k : ℕ) (T ν μ : ℝ) (x y : L2) (f g : ℝ → L2) :=
  point k (x-y) + cost (j-1) 0 T f g + (ν-μ)^2

structure Sample (j k : ℕ) (b : ℝ) (x : L2) (f u : ℝ → L2)
    (w : ℕ → Model ν T) : Prop where
  start : MemHs k x
  force : MemL2Hs (j-1) T f
  strong : StrongOn j b T u
  xlim : Tendsto (fun n => hsNorm k (velocity (w n) 0 - x)) atTop (𝓝 0)
  flim : Tendsto (fun n => cost (j-1) 0 T (drive (w n)) f) atTop (𝓝 0)
  ulim : ∀ t ∈ Icc b T, Tendsto (fun n => hsNorm j (velocity (w n) t - u t)) atTop (𝓝 0)
  glim : Tendsto (fun n => cost (j+1) b T (velocity (w n)) u) atTop (𝓝 0)

theorem approximate (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hk : 0 < b ∨ k = j) (hx : MemHs k x) (hd : Data j T x f) (hu : Solution ν T x f u) :
    ∃ w : ℕ → Model ν T, Sample j k b x f u w := by
  obtain ⟨w,hw,hg⟩ := smooth_inputs hν hT hd.1 hx hd.2.1 hd.2.2
  obtain ⟨hs,hl,hi⟩ := reference_limit le_rfl hν hT hb hk hx hd.2.1 hu w hw hg
  refine ⟨w,hx,hd.2.1,hs,hw,hg,?_,hi⟩
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl ε hε] with n hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (hs_nonneg _ _)]
  exact hn t ht

variable {w : ℕ → Model ν T} {z : ℕ → Model μ T}

theorem Sample.xsq (h : Sample j k b x f u w) :
    Tendsto (fun n => point k (velocity (w n) 0)) atTop (𝓝 (point k x)) :=
  point_lim h.start (fun _ => mem_physical _ _) h.xlim

theorem Sample.fsq (h : Sample j k b x f u w) :
    Tendsto (fun n => integralSq (j-1) 0 T (drive (w n))) atTop
      (𝓝 (integralSq (j-1) 0 T f)) :=
  integral_lim h.force (fun n => drive_mem _ (w n)) h.flim

theorem Sample.usq (h : Sample j k b x f u w) {t : ℝ} (ht : t ∈ Icc b T) :
    Tendsto (fun n => point j (velocity (w n) t)) atTop (𝓝 (point j (u t))) :=
  point_lim (h.strong.mem ht) (fun _ => mem_physical _ _) (h.ulim t ht)

theorem Sample.gsq (h : Sample j k b x f u w) (hb : 0 ≤ b) :
    Tendsto (fun n => integralSq (j+1) b T (velocity (w n))) atTop
      (𝓝 (integralSq (j+1) b T u)) :=
  integral_lim h.strong.square (fun n => (reference_strong j hb (w n)).square) h.glim

theorem Sample.error (h : Sample j k b x f u w) (h' : Sample j k b y g v z) :
    Tendsto (fun n => error j k T ν μ (velocity (w n) 0) (velocity (z n) 0)
      (drive (w n)) (drive (z n))) atTop (𝓝 (error j k T ν μ x y f g)) :=
  ((gap_lim h.start (fun _ => mem_physical _ _) h.xlim
    h'.start (fun _ => mem_physical _ _) h'.xlim).add
    (cost_lim h.force (fun n => drive_mem _ (w n)) h.flim
      h'.force (fun n => drive_mem _ (z n)) h'.flim)).add_const _

theorem Sample.compare (h : Sample j k b x f u w) (h' : Sample j k b y g v z)
    (hb : 0 ≤ b) {t : ℝ} (ht : t ∈ Icc b T) :
    Tendsto (fun n => point j (velocity (w n) t - velocity (z n) t) +
      cost (j+1) b T (velocity (w n)) (velocity (z n))) atTop
        (𝓝 (point j (u t - v t) + cost (j+1) b T u v)) :=
  (gap_lim (h.strong.mem ht) (fun _ => mem_physical _ _) (h.ulim t ht)
    (h'.strong.mem ht) (fun _ => mem_physical _ _) (h'.ulim t ht)).add
    (cost_lim h.strong.square (fun n => (reference_strong j hb (w n)).square) h.glim
      h'.strong.square (fun n => (reference_strong j hb (z n)).square) h'.glim)

end SingleControl.PeriodicQuantitative
