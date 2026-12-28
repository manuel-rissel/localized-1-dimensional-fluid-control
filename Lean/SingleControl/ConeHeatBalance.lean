module
public import SingleControl.ConeHeatMotion
public import SingleControl.PulseRemove

/-! # Physical trajectory, variational trajectory, and cancellation on a pulse train -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {s : Slot} {t : ℝ}

open SingleControl.Cone.Rough
variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}
  {h : Domain (interior A) Γ} {a : Setup f c p φ} {C D₀ : ℝ}

variable {α : ℝ → ℝ} {T : ℝ} {F : ℝ → H (interior A)} {x : X (interior A)}
  {W : ℝ → Scalar (interior A)} {G P : ℝ → H (interior A)}

variable {ι : Type*} [Fintype ι] {S : ι → Slot} {Δ K : ℝ}
  {g : Signals c T} {F₀ : Lp (H (interior A)) 2 (time T)}


theorem scaled_green {c : Arcs Ω Γ} {q : Rough.BoundaryData c}
    (u : WallGreen c z D q) (b : ℝ) : WallGreen c (b • z) (b • D) (b • q) := by
  intro i ψ hψ hk
  have he := congrArg (b * ·) (u i ψ hψ hk)
  rw [← integral_const_mul,← integral_const_mul] at he
  refine Eq.trans (integral_congr_ae ?_) (he.trans (integral_congr_ae ?_))
  · filter_upwards [Lp.coeFn_smul b z,Lp.coeFn_smul b D] with x hz hd
    rw [hz,hd,Pi.smul_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  · filter_upwards [Lp.coeFn_smul b q] with y hy
    rw [hy,Pi.smul_apply,smul_eq_mul]
    ring

theorem Motion.strong (u : Motion h a T x F α W G P) (hg : JointTrace c φ α g) :
    StrongFlux h 1 (fun t => α t • a.Y₀) F g W G := by
  refine ⟨u.continuous,u.diff,?_,P,u.advects,?_,?_⟩
  · filter_upwards [hg,u.graph] with t ht hr
    have he : g t = α t • a.q := by
      apply Lp.ext
      filter_upwards [ht,a.trace,Lp.coeFn_smul (α t) a.q] with y h₁ h₂ h₃
      rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul]
    rw [he]
    exact (scaled_green (smooth_green h a.smooth a.vanishes a.datum) _).change hr
  · simpa only [one_smul] using u.square
  · simpa only [one_smul] using u.equation

theorem Motion.solution (u : Motion h a T x F α W G P) (hg : JointTrace c φ α g)
    (hα : Continuous α) (hf : ⇑F₀ =ᵐ[time T] F) (l : VelocityInterpolation (interior A) K) :
    ∃ v, Rough.Solution l 1 (val (interior A) x) (fun t => α t • a.Y₀) F₀
      (wallSignal h c T g) v (recovered h W) := by
  obtain ⟨_,_,hb⟩ := a.lift.velocity h hα T
  refine ((u.strong hg).rough l hf hb).elim ?_
  intro v hv
  have he : recovered h W 0 = val (interior A) x := by
    rw [recovered,u.initial,reconstruction_curl]
  exact ⟨v,he ▸ hv.2⟩

theorem Motion.balance (u : Motion h a T x F (α + train S) W G P)
    (b : ∀ i, Packet h a (S i)) :
    PhysicalBalance h T S W (fun i => (b i).Q) (fun t => α t • a.Y₀) a.Y₀
      F G P (fun i => (b i).D) := by
  refine ⟨u.continuous,?_,u.square,u.equation,fun i => (b i).balance⟩
  filter_upwards [u.advects] with t ht
  filter_upwards [ht,Lp.coeFn_smul ((α + train S) t) a.Y₀,Lp.coeFn_smul (α t) a.Y₀] with y he hy hy'
  rw [he,hy,Pi.smul_apply,Pi.add_apply,add_smul,hy',Pi.smul_apply,add_assoc]

theorem Motion.reduced_trace (u : Motion h a T x F (α + train S) W G P)
    (hp : Packed T Δ S) (b : ∀ i, Packet h a (S i)) :
    ∀ᵐ t ∂time T, TracePair (remainder S (fun i => (b i).Q) W t)
      (G t - pulseField S (fun i => (b i).D) t) (α t • pairing h a.q) := by
  filter_upwards [u.trace,open_windows S T] with t ht hw
  by_cases hi : ∃ i, t ∈ (S i).window
  · obtain ⟨i,hi⟩ := hi
    intro w
    have h₁ := ht w
    have h₂ := (b i).trace t ((hw i).mpr hi) w
    rw [Pi.smul_apply,Pi.add_apply,train_inside hp hi,smul_eq_mul] at h₁
    rw [Pi.smul_apply,smul_eq_mul] at h₂
    rw [remainder,active_during hp hi,field_inside hp hi hw,map_sub,inner_sub_right,
      inner_sub_right,Pi.smul_apply,smul_eq_mul]
    linarith
  · push Not at hi
    rw [remainder,active_off hi,field_outside hi hw,sub_zero,sub_zero]
    simpa only [Pi.add_apply,train_outside hi,add_zero] using ht

theorem Motion.reduced_graph (u : Motion h a T x F (α + train S) W G P)
    (hp : Packed T Δ S) (b : ∀ i, Packet h a (S i)) :
    ∀ᵐ t ∂time T, DirichletGraph
      (remainder S (fun i => (b i).Q) W t - α t • a.value h)
      (G t - pulseField S (fun i => (b i).D) t - α t • a.diff h) := by
  filter_upwards [u.graph,open_windows S T] with t ht hw
  by_cases hi : ∃ i, t ∈ (S i).window
  · obtain ⟨i,hi⟩ := hi
    have h₂ := (b i).graph t ((hw i).mpr hi)
    rw [Pi.add_apply,train_inside hp hi,add_smul,add_smul] at ht
    rw [remainder,active_during hp hi,field_inside hp hi hw]
    unfold Setup.value Setup.diff at ht ⊢
    convert ht.sub h₂ using 1 <;> abel
  · push Not at hi
    rw [remainder,active_off hi,field_outside hi hw,sub_zero,sub_zero]
    simpa only [Pi.add_apply,train_outside hi,add_zero] using ht

end SingleControl.Cone.Passive
