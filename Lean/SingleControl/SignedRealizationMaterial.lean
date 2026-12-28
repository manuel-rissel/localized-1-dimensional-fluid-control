module
public import SingleControl.SignedRealizationPassage

/-! # Passive trains for the signed source -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


variable {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p I.φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}

/-- A single normalized passive family for a mesh, chosen before both
the observation times and the parameters of the compact family. -/
structure TiledSource (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a₀ : Setup f c p I.φ) (prep : Calibration.Preparation b)
    (J : Inlet.Band p r) (J₀ : Set ℝ) (Z : Inlet.Fibre p r → Prop)
    (τ T ℓ M gain lo hi B K O : ℝ) (ψ : ℝ → ℝ) where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ t, O * |χ t| ≤ 1
  pos : 0 < T^6*ℓ
  family : SlotFamily dom (change_trace tube dom a₀ (level_trace I smooth)) b (T^6*ℓ)
  tiled : Tiled f A E δ B K a₀.θ J J₀ Z τ T ℓ M gain lo hi (timing 0 pos)
    (family.atTime 0).Q ψ
  all : ∀ (s : Slot), s.r = T^6*ℓ → ∀ d : ℝ, |d| ≤ O →
    IncidentPacket f A E δ B T ℓ s (d • (family.atTime s.stop).Q)

theorem make_source (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a₀ : Setup f c p I.φ) (data : PrepBounds f δ a₀.Y prep B₁ O B K)
    (tiles : SpatialTiles I f a₀.θ J J₀ Z a₀.Y prep τ T ℓ M gain lo hi B₁ O ψ)
    (hT : T ∈ Ioc (0:ℝ) 1) (hf : ℓ < δ) (hl : ℓ ≤ T^2) :
    Nonempty (TiledSource tube dom a₀ prep J J₀ Z τ T ℓ M gain lo hi B K O ψ) := by
  obtain ⟨ι,_,u,g,κ,χ,ht,hw,hlabel,hκ,hs,hχ,he⟩ := tiles
  let a := change_trace tube dom a₀ (level_trace I hs)
  have hr := mul_pos (pow_pos hT.1 6) hw.width
  obtain ⟨path⟩ := passive_family tube dom a prep.smooth prep.support hr
  have hp (e : ℝ) (d : ℝ) (hd : |d| ≤ max 1 O) :=
    frozen_packet (a := a) data (path.atTime e) tube he hw hT hf hl rfl hd
  refine ⟨⟨χ,hs,hχ,hr,path,?_,?_⟩⟩
  · have h₁ := hp 0 1 (by rw [abs_one]; exact le_max_left _ _)
    have h₀ : frozen 1 g = g := by funext i; rw [frozen,one_smul]
    rw [h₀,one_smul] at h₁
    exact ⟨ι,_,u,g,b,prep,-a₀.Y,_,κ,_,ht,h₁,(path.atTime 0).represents,hlabel,hκ⟩
  intro s hr' d hd
  refine ⟨ι,inferInstance,u,frozen d g,b,prep,K,-a₀.Y,d • (path.atTime s.stop).W,?_,?_⟩
  · rw [hr']
    exact hp s.stop d (hd.trans (le_max_right _ _))
  intro t h
  rw [hr'] at h
  exact (path.atTime s.stop).scaled_represents d h

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


variable {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p I.φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}

variable (src : TiledSource tube dom a₀ prep J J₀ Z τ T ℓ M gain lo hi B K O ψ)

def TiledSource.setup : Setup f c p (fun s => I.φ s * src.χ (p.u s)) :=
  change_trace tube dom a₀ (level_trace I src.smooth)

def TiledSource.unit : Scalar (interior A) := (src.family.atTime 0).Q 0

def TiledSource.state (s : Slot) (d : ℝ) := d • (src.family.atTime s.stop).Q
def TiledSource.grad (s : Slot) (d : ℝ) := d • (src.family.atTime s.stop).D

theorem TiledSource.stopped (s : Slot) (d : ℝ) :
    src.state s d s.stop = d • src.unit :=
  congrArg (d • ·) (src.family.ends s.stop).1

theorem TiledSource.sent {h : ℝ}
    (src : TiledSource tube dom a₀ prep J J₀ Z τ T (gain*h) M gain lo hi B K O ψ)
    (hp : Calibrated dom c p I a₀.Y₀ f E δ B a₀.θ J J₀ Z τ T M gain h C duration Q) :
    ∃ w, Calibration.Delivered f A E δ B M K gain T lo hi h ψ (Q src.unit) w :=
  hp.deliver src.tiled

theorem TiledSource.train
    (hp : PacketPassage dom c p I a₀.Y₀ f E δ B T ℓ h C duration Q)
    (hr : ∀ i, (σ i).r = T^6*ℓ) (ha : ∀ i, |am i| ≤ O) :
    Mesh.PassageBounds dom Q σ (fun i => src.state (σ i) (am i)) h C ∧
    ∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (src.state (σ i) (am i)) W :=
  hp.train (fun i => src.all _ (hr i) _ (ha i))

theorem TiledSource.sampled (Q : Scalar (interior A) →L[ℝ] Scalar (interior A))
    (s : Slot) (d : ℝ) : Q (src.state s d s.stop) = d • Q src.unit := by
  rw [src.stopped,map_smul]

theorem TiledSource.trace (hr : s.r = T^6*ℓ) (d : ℝ) (ht : t ∈ Flux.times s.stop s.r) :
    TracePair (src.state s d t) (src.grad s d t)
      (wallPulse b s d t • Cone.Passive.pairing dom src.setup.q) := by
  rw [hr] at ht
  unfold wallPulse
  rw [hr]
  exact (src.family.atTime _).scaled_trace d ht

theorem TiledSource.passive (hr : s.r = T^6*ℓ) (d : ℝ) :
    PassiveFlux s (src.state s d)
      (Calibration.signedDrift (driftPulse b s) a₀.Y₀ (src.state s d) - src.grad s d) := by
  unfold driftPulse
  rw [hr]
  exact (src.family.atTime _).scaled_passive d s rfl hr

theorem TiledSource.graph (hr : s.r = T^6*ℓ) (d : ℝ) :
    ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r),
      DirichletGraph (src.state s d t - wallPulse b s d t • src.setup.value dom)
        (src.grad s d t - wallPulse b s d t • src.setup.diff dom) := by
  unfold wallPulse
  rw [hr]
  exact (src.family.atTime _).scaled_graph d

theorem TiledSource.square (hr : s.r = T^6*ℓ) (d : ℝ) :
    MemLp (src.grad s d) 2 (volume.restrict (Flux.times s.stop s.r)) := by
  rw [hr]
  exact (src.family.atTime _).scaled_gradient d

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


variable {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p I.φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}

variable (src : TiledSource tube dom a₀ prep J J₀ Z τ T ℓ M gain lo hi B K O ψ)
open SingleControl.Mesh
open SingleControl.Pulse.Cartesian.SlotEnergy

variable {S Δ γ limit slope X₀ : ℝ}
  {α A₀ : ℝ → ℝ} {η η₀ : Signals c S}

def TiledSource.states (σ : Fin n → Slot) (am : Fin n → ℝ) (i : Fin n) :=
  src.state (σ i) (am i)
def TiledSource.grads (σ : Fin n → Slot) (am : Fin n → ℝ) (i : Fin n) :=
  src.grad (σ i) (am i)

theorem TiledSource.material
    (hp : PacketPassage dom c p I a₀.Y₀ f E δ B T ℓ h C duration Q)
    (hr : ∀ i, (σ i).r = T^6*ℓ) (ha : ∀ i, |am i| ≤ O)
    (hC : 0 ≤ C) (pack : Packed S Δ σ)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h S)
    (hc : C*h ≤ 1) (hw : T^6*ℓ ≤ C*h)
    (hm : ∀ i, (σ i).bound ≤ C*h) (hb : T^6*ℓ*Pulse.mass b ≤ C*h)
    (hv : Velocity S C (fun t => A₀ t • a₀.Y₀))
    (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖a₀.Y₀ x‖ ≤ C)
    (hn : ∀ t, α t = A₀ t + Mesh.total (driftTrain b σ) t)
    (he : ∀ᵐ t ∂time S, η t = η₀ t + Mesh.total (wallTrain b σ am) t • src.setup.q) :
    Material dom c a₀.Y₀ S Δ γ h C σ α A₀ η η₀ src.setup.q (wallTrain b σ am)
      (driftTrain b σ) (src.states σ am) (src.grads σ am) := by
  refine ⟨hC,pack,hs,hc,fun i => (hr i).trans_le hw,hm,?_,
    fun i => (drift_train_smooth prep.smooth σ i).continuous,hv,hy,
    fun i => scaled_support prep.support (σ i) (am i),
    fun i => (gamma_support prep.support (σ i)).2,hn,he,
    fun i t ht => src.trace (hr i) (am i) ht,
    fun i => src.passive (hr i) (am i),(src.train hp hr ha).2⟩
  intro i
  unfold driftTrain driftPulse
  rw [gamma_budget _ _ (σ i).pos,hr i]
  exact hb

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


variable {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p I.φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}

variable (src : TiledSource tube dom a₀ prep J J₀ Z τ T ℓ M gain lo hi B K O ψ)
open SingleControl.Mesh
open SingleControl.Pulse.Cartesian.SlotEnergy

variable {S Δ γ limit slope X₀ : ℝ}
  {α A₀ : ℝ → ℝ} {η η₀ : Signals c S}

theorem TiledSource.regular
    (mat : Material dom c a₀.Y₀ S Δ γ h C σ α A₀ η η₀ src.setup.q (wallTrain b σ am)
      (driftTrain b σ) (src.states σ am) (src.grads σ am))
    (hr : ∀ i, (σ i).r = T^6*ℓ) (hf : ∀ i, 0 < origin (σ i) (γ*h))
    (ho : StrictMono (ends σ)) (hc : ContDiff ℝ ∞ A₀)
    (hl : 0 ≤ limit) (ha : ∀ t ∈ Icc 0 S, |A₀ t| ≤ limit)
    (hv : ∀ i, (∫ t in Icc (origin (σ i) (γ*h)) (σ i).stop, |deriv A₀ t|) ≤ X₀)
    (hx : 1 ≤ X₀) (he : ∀ᵐ t ∂time S, η₀ t = A₀ t • a₀.q)
    (hs : SmoothLift (a₀.value dom) (a₀.diff dom) slope) :
    Regular mat a₀.q a₀.smooth src.setup.smooth limit slope X₀ := by
  refine ⟨hf,ho,a₀.wind,?_,hc,wall_train_smooth prep.smooth σ am,hl,ha,hv,hx,he,
    a₀.vanishes,src.setup.vanishes,a₀.datum,src.setup.datum,hs,fun i => src.square (hr i) _,
    fun i => src.graph (hr i) _⟩
  rw [show α = fun t => A₀ t + Mesh.total (driftTrain b σ) t from funext mat.split]
  exact hc.continuous.add (continuous_finsetSum _ fun i _ =>
    (drift_train_smooth prep.smooth σ i).continuous)

theorem TiledSource.incoming (σ : Fin n → Slot) (am : Fin n → ℝ)
    (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) (i : Fin n) :
    Mesh.packet σ Q (src.states σ am) i = am i • Q src.unit :=
  src.sampled Q (σ i) (am i)

end

end SingleControl.SignedRealization
