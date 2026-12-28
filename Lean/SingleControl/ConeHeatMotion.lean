module
public import SingleControl.ConeHeatChange

/-! # Strong vorticity solution for a smooth one-profile amplitude -/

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


structure Motion (h : Domain (interior A) Γ) (a : Setup f c p φ) (T : ℝ)
    (x : X (interior A)) (F : ℝ → H (interior A)) (α : ℝ → ℝ)
    (W : ℝ → Scalar (interior A)) (G P : ℝ → H (interior A)) : Prop where
  initial : W 0 = curl (interior A) x
  continuous : ContinuousOn W (Icc 0 T)
  diff : MemLp G 2 (time T)
  graph : ∀ᵐ t ∂time T, DirichletGraph (W t - α t • a.value h) (G t - α t • a.diff h)
  advects : ∀ᵐ t ∂time T, ∀ᵐ y ∂volume.restrict (interior A),
    P t y = W t y • (recover h (W t) y + (α t • a.Y₀ : H (interior A)) y)
  square : MemLp (fun t => P t - G t + turnField (interior A) (F t)) 2 (time T)
  equation : WeakFlux T W (fun t => P t - G t + turnField (interior A) (F t))

section
variable [pa : GatePair]
variable {d : Chart (interior A) (frontier (interior A))} {w : HarmonicLifts d}
  {j : TraceLifts w}

theorem Setup.of_segment (a : Setup f c p φ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (j : TraceLifts w) (hd : c.Aligned d)
    (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ))
    (hy : a.Y₀ = oneLift j) (hT : 0 < T) (hα : Continuous α) (h₀ : α 0 = 0)
    (hf : MemLp F 2 (time T))
    (u : ScalarSegment j 1 0 T F x (fun _ => 0) (Wall.scale α)) (hu : u.graphBound) :
    ∃ G P, Motion h a T x F α (totalCurl u) G P := by
  have hb : Continuous (Wall.scale α) := continuous_const.mul hα
  obtain ⟨G,P,hG,hg,he,hs,hw⟩ := segment_balance u hu hT continuous_const hb hf
  simp only [one_smul] at hs hw
  refine ⟨G,P,?_,u.continuous.add (hb.smul continuous_const).continuousOn,hG,?_,?_,hs,hw⟩
  · rw [totalCurl,Wall.scale,h₀,mul_zero,zero_smul,add_zero,u.initial]
  · filter_upwards [hg] with t ht
    have hv := ht.sub (a.graph h hφ j hd hp α t)
    rw [totalCurl]
    convert hv using 1 <;> abel
  · filter_upwards [he] with t ht
    filter_upwards [ht,Lp.coeFn_add (recovered h (totalCurl u) t) (α t • oneLift j)] with y hi hr
    rw [hi,segment_velocity u h,scaled_velocity,hr,Pi.add_apply,hy]
    rfl
end

theorem Setup.motion (a : Setup f c p φ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hT : 0 < T) (hα : ContDiff ℝ ∞ α) (h₀ : α 0 = 0)
    (x : X (interior A)) (hf : MemLp F 2 (time T)) :
    ∃ W G P, Motion h a T x F α W G P := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨d,hd⟩ := c.aligned_chart h
  have h' := domain_whole_wall h
  obtain ⟨m⟩ := h'.harmonic_lifts h'.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := m.trace_lifts h' hd.oriented
  have he : ∃ u : ScalarSegment j 1 0 T F x (fun _ => 0) (Wall.scale α), u.graphBound := by
    exact Eq.mp (congrArg (fun t => ∃ u : ScalarSegment j 1 0 t F x
      (fun _ => 0) (Wall.scale α), u.graphBound) (zero_add T))
      (make_active (s := 0) j one_pos hT x (F := F) (by simpa only [zero_add] using hf) hα)
  obtain ⟨u,hu⟩ := he
  exact ⟨_,a.of_segment h hφ j hd rfl (a.lift.unique (profile_lift p hφ hne hd j) h)
    hT hα.continuous h₀ hf u hu⟩

theorem Motion.trace (u : Motion h a T x F α W G P) :
    ∀ᵐ t ∂time T, TracePair (W t) (G t) (α t • pairing h a.q) := by
  filter_upwards [u.graph] with t ht
  intro v
  have hp := poisson_pair h ht v
  have hg := (smooth_green h a.smooth a.vanishes a.datum).pair h v
  rw [real_inner_comm,real_inner_comm (curl (interior A) v),map_sub,map_smul,
    inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at hp
  rw [Pi.smul_apply,smul_eq_mul,pairing,← hg]
  unfold Setup.value Setup.diff at hp
  linarith

end SingleControl.Cone.Passive
