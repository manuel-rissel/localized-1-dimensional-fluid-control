module
public import SingleControl.ConeHeatData
public import SingleControl.PulseCorrection

/-! # Realization of observed data and uniform packet estimates -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 1400000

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

variable {R : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}
  {v : V (interior A) T} {N H₀ γ β : ℝ} {Z : ℝ → Scalar (interior A)}

variable {m n : ℕ} {d : ListData m} {x₀ H₀ : ℝ} {hh : 0 < H₀}


def inputs (h : Domain (interior A) Γ) (x : X (interior A))
    (F₀ : Lp (H (interior A)) 2 (time T)) (g : Signals c T)
    (B : V (interior A) T →L[ℝ] Load (interior A) T) : Inputs (interior A) T :=
  ⟨val (interior A) x,Rough.wallLoad h 1 F₀ g,B,F₀⟩

theorem Motion.physical_data (u : Motion h a T x F (α + train S) W G P)
    (hp : Packed T Δ S) (b : ∀ i, Packet h a (S i))
    (hg : JointTrace c φ α g) (hf : ⇑F₀ =ᵐ[time T] F)
    (hr : Multiplies T (fun t => α t • a.Y₀) R) (hb : Transported B R)
    (hm : ∀ᵐ x ∂volume.restrict (interior A), ‖a.Y₀ x‖ ≤ N)
    (hy : Velocity T N (fun t => α t • a.Y₀))
    (hc : ∀ i, TimePacket h (S i).r C (S i).stop (b i).Q (b i).flow)
    (hs : ∀ i, SlotEnergy.Slice h (S i) (γ*H₀) β (remainder S (fun j => (b j).Q) W)
      (b i).Q (fun t => α t • a.Y₀)) :
    ∃ (J : Load (interior A) T)
      (q : PhysicalData h T γ H₀ β C N S W J),
      BodyWall q.F q.g (Rough.wallLoad h 1 F₀ g) ∧ DriftLoad q.Y B ∧
      q.lift = a.Y₀ ∧ q.flow = (fun i => (b i).flow) := by
  obtain ⟨v,hv,_⟩ := remainder_graph h S u.continuous (Q := fun i => (b i).Q)
    (fun i => (b i).cont)
  have hw := a.body_wall h hg hf
  have hd := drift_load hr hb
  have he := linear_load h hw hd hv
  exact ⟨_,⟨_,_,_,_,_,_,_,_,_,u.balance b,hm,hy.measurable,hy.bound,
    u.reduced_trace hp b,he,hc,hs⟩,hw,hd,rfl,rfl⟩

theorem Motion.observed
    (u : Motion h a T x F (α + train (d.slots (n := n) x₀ H₀ hh)) W G P)
    (hp : Packed T Δ (d.slots (n := n) x₀ H₀ hh))
    (b : ∀ i, Packet h a (d.slots (n := n) x₀ H₀ hh i))
    (hg : JointTrace c φ α g) (hf : ⇑F₀ =ᵐ[time T] F)
    (hr : Multiplies T (fun t => α t • a.Y₀) R) (hb : Transported B R)
    (hm : ∀ᵐ x ∂volume.restrict (interior A), ‖a.Y₀ x‖ ≤ N)
    (hy : Velocity T N (fun t => α t • a.Y₀))
    (hc : ∀ i, TimePacket h (d.slots x₀ H₀ hh i).r C (d.slots x₀ H₀ hh i).stop
      (b i).Q (b i).flow)
    (hs : ∀ i, SlotEnergy.Slice h (d.slots x₀ H₀ hh i) (lag m * H₀) β
      (remainder (d.slots x₀ H₀ hh) (fun j => (b j).Q) W)
      (b i).Q (fun t => α t • a.Y₀)) :
    Observed h f a.Y (fun _ => fullTrace f a.θ φ) a.Y₀ β C N x₀ d n H₀ hh
      (inputs h x F₀ g B) (W T) := by
  refine (u.physical_data hp b hg hf hr hb hm hy hc hs).elim ?_
  intro J hj
  obtain ⟨q,hw,hd,hl,he⟩ := hj
  refine ⟨W,J,q,rfl,hw,hd,?_,hl,?_⟩
  · rw [u.initial]
    change val (interior A) (reconstruction h.curl_bijective (curl (interior A) x)) =
      val (interior A) x
    rw [reconstruction_curl]
  · rw [he]
    exact fun i => (b i).solves

theorem Setup.uniform_packets {U : Type} [TopologicalSpace U] (a : Setup f c p φ)
    (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (D : Program U m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hr : 0 < r) (y : ℝ) (n : ℕ) (k : U)
      (i : Fin n × Fin m) (b : Packet h a ((D.data k).slots y r hr i)),
      TimePacket h ((D.data k).slots y r hr i).r C ((D.data k).slots y r hr i).stop
        b.Q b.flow := by
  obtain ⟨C,hC,hb⟩ := a.bounds tube h hφ D.base
  obtain ⟨η,hη,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  have ht : Tendsto (fun r => r*(D.base.G+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (D.base.G+1)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hη),Ioo_mem_nhdsGT zero_lt_one] with r hm hu
  intro hr y n k i b
  let s := (D.data k).slots y r hr i
  have hi : s.r ∈ Ioo 0 η := ⟨s.pos,((D.data k).radius_bounds y hr hu.2.le i).2.trans_lt hm⟩
  exact he hi i.2 s rfl rfl rfl b

end SingleControl.Cone.Passive
