module
public import SingleControl.AppendixWallSolution

/-! # Subtraction of different vorticity profiles on distinct slots -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open Planar.WallData (read read_ae trace_iff)
variable {L δ C C₁ : ℝ} {f : Frame L} {A E Ω Γ : Set Plane} {h : Domain (interior A) Γ}
  {Y : Plane → Plane} {V : H (interior A)} {v : H1 (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}
  {s : Switched.Stream} {a : ℝ → ℝ} {g : ℝ → Plane → ℝ} {T t Δ : ℝ}
  {ι : Type*} [Fintype ι] {S : ι → Slot} {φ : ι → ℝ → ℝ} {p : ι → Switched.Stream}
  {x : Scalar (interior A)} {W : ℝ → Scalar (interior A)} {D F : ℝ → H (interior A)}
  {u : ℝ → H1 (interior A)}

def excitation (g : ℝ → Plane → ℝ) (S : ι → Slot) (p : ι → Switched.Stream)
    (t : ℝ) : Plane → ℝ :=
  g t + ∑ i, (S i).signal t • (p i).ψ

theorem smooth_excitation (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (S : ι → Slot) (p : ι → Switched.Stream) :
    ContDiff ℝ ∞ (Function.uncurry (excitation g S p)) := by
  have he : Function.uncurry (excitation g S p) =
      fun x : ℝ × Plane => g x.1 x.2 + ∑ i, (S i).signal x.1 • (p i).ψ x.2 := by
    ext x
    simp [Function.uncurry,excitation]
  rw [he]
  exact hg.add (ContDiff.sum (fun i _ =>
    ((S i).smooth.comp contDiff_fst).smul ((p i).smooth.comp contDiff_snd)))

theorem excitation_on (hp : Packed T Δ S) {i : ι} (hi : t ∈ (S i).window) :
    excitation g S p t = g t + (S i).signal t • (p i).ψ := by
  rw [excitation,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  have hz : (S j).signal t = 0 := Function.notMem_support.mp (fun h =>
    disjoint_left.mp (hp.separated hj) ((S j).support (subset_tsupport _ h)) hi)
  rw [hz,zero_smul]

theorem excitation_off (hi : ∀ i, t ∉ (S i).window) : excitation g S p t = g t := by
  rw [excitation,Finset.sum_eq_zero,add_zero]
  intro i _
  have hz : (S i).signal t = 0 := Function.notMem_support.mp (fun h =>
    hi i ((S i).support (subset_tsupport _ h)))
  rw [hz,zero_smul]

theorem read_sum (dom : Domain Ω Γ) {g q : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (b : ℝ) :
    let he : ContDiff ℝ ∞ (g+b • q) := hg.add (contDiff_const.smul hq)
    read dom he.continuous = read dom hg.continuous + b • read dom hq.continuous ∧
    read dom (smooth_gradient he).continuous =
      read dom (smooth_gradient hg).continuous + b • read dom (smooth_gradient hq).continuous := by
  intro he
  constructor
  · apply Lp.ext
    filter_upwards [read_ae dom he.continuous,read_ae dom hg.continuous,read_ae dom hq.continuous,
      Lp.coeFn_add (read dom hg.continuous) (b • read dom hq.continuous),
      Lp.coeFn_smul b (read dom hq.continuous)] with x hx hg' hq' ha hs
    simp only [hx,ha,Pi.add_apply,hs,Pi.smul_apply,hg',hq']
  · apply Lp.ext
    filter_upwards [read_ae dom (smooth_gradient he).continuous,
      read_ae dom (smooth_gradient hg).continuous,read_ae dom (smooth_gradient hq).continuous,
      Lp.coeFn_add (read dom (smooth_gradient hg).continuous)
        (b • read dom (smooth_gradient hq).continuous),
      Lp.coeFn_smul b (read dom (smooth_gradient hq).continuous)] with x hx hg' hq' ha hs
    rw [hx,ha,Pi.add_apply,hs,Pi.smul_apply,hg',hq']
    change gradMap (fderiv ℝ (g+b • q) x) =
      gradMap (fderiv ℝ g x) + b • gradMap (fderiv ℝ q x)
    rw [fderiv_add (hg.differentiable (by simp) x)
      ((hq.differentiable (by simp) x).const_smul b),map_add,
      ((hq.differentiable (by simp) x).hasFDerivAt.const_smul b).fderiv,map_smul]

theorem reduced_graph (hp : Packed T Δ S) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (b : ∀ i, WallPacket h f Y V (φ i) (p i) (S i))
    (hu : ∀ᵐ t ∂time T, Planar.WallData.HasTrace h (excitation g S p t) (W t) (D t)) :
    ∀ᵐ t ∂time T, DirichletGraph
      (remainder S (fun i => (b i).Q) W t - read h (smooth_slice hg t).continuous)
      (D t - pulseField S (fun i => (b i).D) t -
        read h (smooth_gradient (smooth_slice hg t)).continuous) := by
  filter_upwards [hu,open_windows S T] with t ht hw
  by_cases hi : ∃ i, t ∈ (S i).window
  · obtain ⟨i,hi⟩ := hi
    have h₂ := (b i).graph t ((hw i).mpr hi)
    rw [excitation_on hp hi] at ht
    have he : ContDiff ℝ ∞ (g t + (S i).signal t • (p i).ψ) :=
      (smooth_slice hg t).add (contDiff_const.smul (p i).smooth)
    have hm := (trace_iff h he (fun _ _ => rfl) _ _).mp ht
    obtain ⟨h₁,h₃⟩ := read_sum h (smooth_slice hg t) (p i).smooth ((S i).signal t)
    rw [h₁,h₃] at hm
    rw [remainder,active_during hp hi,field_inside hp hi hw]
    convert hm.sub h₂ using 1 <;> abel
  · push Not at hi
    rw [excitation_off hi] at ht
    rw [remainder,active_off hi,field_outside hi hw,sub_zero,sub_zero]
    exact (trace_iff h (smooth_slice hg t) (fun _ _ => rfl) _ _).mp ht

end SingleControl.AppendixWall
