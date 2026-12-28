module
public import SingleControl.ConeHeatFlux

/-! # The arclength wall trace on the same passive solutions -/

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
variable {c : Arcs Ω Γ} {φ : ℝ → ℝ} {q : Rough.BoundaryData c}

/-- The trace on the physical wall, as a functional on tangent velocities. -/
def pairing (h : Domain Ω Γ) (q : Rough.BoundaryData c) (w : X Ω) :=
  ⟪q,traceMap h c (tangent Ω w)⟫_ℝ

theorem Lifted.trace (a : Lifted Ω (s.r^2) M Y (pulse s) ζ) (h : Domain Ω Γ)
    (hζ : ContDiff ℝ ∞ ζ) (ho : OnWall c ζ) (hq : ⇑q =ᵐ[Inlet.ds c] ζ ∘ c.ξ)
    (ht : t ∈ Flux.times s.stop s.r) :
    TracePair (a.Q h hζ t) (a.L h hζ t) (s.signal t • pairing h q) := by
  intro w
  have ha := poisson_pair h (a.p.poisson _ (since_in (s := s) ht)).graph w
  have hb := (smooth_green h hζ ho hq).pair h w
  rw [real_inner_comm,real_inner_comm (curl Ω w)] at ha
  rw [Q,L,state,gradState,map_add,map_smul,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,pulse_since,Pi.smul_apply,smul_eq_mul,pairing]
  linarith [congrArg (s.signal t * ·) hb]

theorem trace_value (h : Domain Ω Γ) (hφ : SingleControl.Inlet.Trace c φ)
    (hin : ∀ y ∈ Ioo 0 c.L, ζ (c.ξ y) = φ y)
    (hoff : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → ζ x = 0) :
    OnWall c ζ ∧ φ =ᵐ[Inlet.ds c] ζ ∘ c.ξ := by
  refine ⟨fun x hx hn => hoff x hx (fun h => hn (image_mono subset_union_left h)),?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy
  by_cases hi : y ∈ Ioo 0 c.L
  · exact (hin _ hi).symm
  have hm := union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy
  have hn : c.ξ y ∉ c.ξ '' Ioo 0 c.L := by
    rintro ⟨x,hx,he⟩
    exact hi (c.inj (Or.inl (Ioo_subset_Icc_self hx)) hm he ▸ hx)
  rw [Function.comp_apply,hoff _ (c.frontier_mem h hm) hn,hφ.off _ hi]

variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane}

/-- Common data for all slots, independent of shape, radius, amplitude and time. -/
structure Setup (f : Frame L) (c : Arcs (interior A) Γ) (p : Densities c)
    (φ : ℝ → ℝ) where
  θ : ℝ
  Y₀ : H (interior A)
  Y : Plane → Plane
  M : Scalar (interior A) →L[ℝ] H (interior A)
  ζ : Plane → ℝ
  q : Rough.BoundaryData c
  aligned : AlignedFrame f c θ
  lift : ProfileLift p Y₀
  field : Field M Y
  represents : ⇑Y₀ =ᵐ[volume.restrict (interior A)] fun x => vector (Y x)
  flux : InletFlux p Y
  smooth : ContDiff ℝ ∞ ζ
  wall : ∀ s, ζ (f.point s) = fullTrace f θ φ s
  inlet : ∀ y ∈ Ioo 0 c.L, ζ (c.ξ y) = φ y
  off : ∀ x ∈ frontier (interior A), x ∉ c.ξ '' Ioo 0 c.L → ζ x = 0
  vanishes : OnWall c ζ
  trace : ⇑q =ᵐ[Inlet.ds c] φ
  datum : ⇑q =ᵐ[Inlet.ds c] ζ ∘ c.ξ

variable {c : Arcs (interior A) Γ} {p : Densities c}

theorem setup (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (p : Densities c) (hφ : SingleControl.Inlet.Trace c φ) : Nonempty (Setup f c p φ) := by
  obtain ⟨θ,Y₀,Y,r,a,hy,he,hf⟩ := profile_coordinates tube h p
  obtain ⟨M,hM⟩ := field_of_profile h a hy he
  obtain ⟨ζ,hζ,hw,hin,hoff⟩ := full_extension_data tube h r hφ
  obtain ⟨ho,hq⟩ := trace_value h hφ hin hoff
  have hq' := (Inlet.trace_Lp hφ).coeFn_toLp
  exact ⟨⟨θ,Y₀,Y,M,ζ,_,r,a,hM,he,hf,hζ,hw,hin,hoff,ho,hq',hq'.trans hq⟩⟩

theorem Setup.solves (a : Setup f c p φ) (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    {m : ℕ} (d : ListData m) : Solvable f A a.Y d (fun _ => fullTrace f a.θ φ) δ :=
  solvable tube h a.field a.smooth a.wall d

end SingleControl.Cone.Passive
