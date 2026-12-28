module
public import SingleControl.SignedRealizationSpatial

/-! # Passage estimates for signed trace data -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}

/-- Preserve the actual scalar representative used by the passive
equation when estimating its kinetic and fourth moment bounds. -/
theorem packet_transfer {y : ℝ → Scalar (interior A)}
    (hp : TimePacket dom s.r C s.stop y W) (hc : C ≤ D)
    (hz : ∀ t ∈ Flux.times s.stop s.r, ⇑(z t) =ᵐ[volume.restrict (interior A)] W t) :
    TimePacket dom s.r D s.stop z W := by
  have he (t : ℝ) (ht : t ∈ Flux.times s.stop s.r) : z t = y t :=
    Lp.ext ((hz t ht).trans (hp.represents t ht).symm)
  refine ⟨hp.cont.congr he,hz,⟨fun t ht => (hp.data.mass t ht).trans hc,hp.data.integrable,
    hp.data.timeNorm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)),
    fun t ht ψ hψ => (hp.data.energy t ht ψ hψ).mono s.pos hc⟩,?_,?_,hp.normCont⟩
  · intro t ht
    rw [he t ht]
    exact (hp.physical t ht).mono hc
  · intro t ht
    rw [he t ht]
    exact hp.fourth t ht

structure PacketPassage (dom : Domain (interior A) Γ) (c : Arcs (interior A) Γ)
    (p : Densities c) (I : Law p) (Y : H (interior A)) (f : Frame L) (E : Set Plane)
    (δ B T ℓ h C duration : ℝ) (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) : Prop where
  kick : Mesh.Kick dom c Y I.φ Q (-duration) duration
  contract : ∀ z, ‖Q z‖ ≤ ‖z‖
  displace : ∀ z, ‖Pulse.Cartesian.recover dom (Q z-z)‖ ≤ C*h*‖z‖
  packet : ∀ s z, IncidentPacket f A E δ B T ℓ s z →
    (∃ W, TimePacket dom s.r C s.stop z W) ∧ PhysicalBounds dom s.r C (Q (z s.stop))

variable {duration : ℝ}

theorem PacketPassage.train (hp : PacketPassage dom c p I Y f E δ B T ℓ h C duration Q)
    (hs : ∀ i, IncidentPacket f A E δ B T ℓ (σ i) (P i)) :
    Mesh.PassageBounds dom Q σ P h C ∧
    ∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (P i) W :=
  ⟨⟨hp.contract,hp.displace,fun i => (hp.packet _ _ (hs i)).2⟩,
    fun i => (hp.packet _ _ (hs i)).1⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}

theorem scale_down (hr : 0 < r) : Tendsto (fun h : ℝ => r*h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul r).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hr hh

theorem packet_passage (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hB : 0 ≤ B) (hT : 0 < T) (hM : 0 < M) {gain : ℝ} (hg : 0 < gain) :
    ∃ C₀ ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {c : Arcs (interior A) Γ}
      {p : Densities c} {I : Law p} {Y : H (interior A)} {S : Set Plane} {G : Plane → Plane}
      {v : Cut.Passage (interior A)} {duration C : ℝ},
      Execution dom p I Y S G v (gain*h) M duration → Motion.Thin (interior A) S (M*(gain*h)) →
      C₀ ≤ C → PacketPassage dom c p I Y f E δ B T (gain*h) h C duration
        (v.operator dom.isOpen) := by
  obtain ⟨U,hU,V,hV,hp⟩ := Calibration.packet_estimates tube dom hB hT M
  obtain ⟨H,hH,hd⟩ := Motion.velocity_displacement tube dom
  let C₀ := max U (max V (H*M*gain))
  have hu : U ≤ C₀ := le_max_left _ _
  have hv : V ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hc : H*M*gain ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀,hU.trans hu,?_⟩
  have ht := scale_down hg
  filter_upwards [ht.eventually ((scale_down hM).eventually hd),
    ht.eventually ((scale_down (pow_pos hT 6)).eventually hp),self_mem_nhdsWithin] with h hs he hh
  change 0 < h at hh
  intro c p I Y S G v duration C ex thin hC
  refine ⟨ex.kick,fun z => ex.step.contraction (ex.acts z),?_,?_⟩
  · intro z
    refine (hs _ _ _ ex.step thin z _ (ex.acts z)).trans ?_
    rw [← mul_assoc H,← mul_assoc (H*M)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc.trans hC) hh.le)
      (norm_nonneg _)
  rintro s z ⟨ι,_,u,a,b,prep,K,Z,W,hw,hz⟩
  have hm : Calibration.Moves A S G (gain*h) M := by
    simpa only [fluid_closed tube] using ex.moves
  rw [← hw.radius] at he
  obtain ⟨⟨y,hy⟩,ht'⟩ := he hw
  have hz' := hz s.stop (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))
  exact ⟨⟨W,packet_transfer hy (hu.trans hC) hz⟩,
    (ht' hm ex.step (ex.acts _) hz').mono (hv.trans hC)⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}

variable {ι₀ : Set ℝ} {J : Inlet.Band p r}
    {C₀ : Inlet.Fibre p r → Prop} {τ gain lo hi duration : ℝ} {ψ κ φ : ℝ → ℝ}

theorem tiled_delivery (ex : Execution dom p I Y S G v ℓ M duration)
    (hsel : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      Labels f θ J ι₀ C₀ τ T ℓ g μ → (∀ y, |μ y| ≤ M) → (∀ y, |f.k y| ≤ M) →
      Calibration.Selection f (closure (interior A)) S G T ℓ (T^6*ℓ) M g μ)
    (hh : 0 < h) (he : ℓ = gain*h) (hf : ∀ y, |f.k y| ≤ M)
    (ht : Tiled f A E δ B K θ J ι₀ C₀ τ T ℓ M gain lo hi s z ψ) :
    ∃ w, Calibration.Delivered f A E δ B M K gain T lo hi h ψ
      (v.operator dom.isOpen (z s.stop)) w := by
  obtain ⟨ι,_,u,a,b,prep,Z,W,κ,φ,g,hw,hz,hl,hκ⟩ := ht
  have hs := hsel hl hκ hf
  rw [fluid_closed hw.tube,← hw.radius] at hs
  exact Calibration.delivery hw hs g hh he ex.step (ex.acts _)
    (hz _ (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _))))

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}

variable {ι₀ : Set ℝ} {J : Inlet.Band p r}
    {C₀ : Inlet.Fibre p r → Prop} {τ gain lo hi duration : ℝ} {ψ κ φ : ℝ → ℝ}

structure Calibrated (dom : Domain (interior A) Γ) (c : Arcs (interior A) Γ)
    (p : Densities c) (I : Law p) (Y : H (interior A)) (f : Frame L) (E : Set Plane)
    (δ B θ : ℝ) (J : Inlet.Band p r) (J₀ : Set ℝ) (C₀ : Inlet.Fibre p r → Prop)
    (τ T M gain h C duration : ℝ) (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) : Prop
    extends PacketPassage dom c p I Y f E δ B T (gain*h) h C duration Q where
  deliver : ∀ {s z ψ K lo hi}, Tiled f A E δ B K θ J J₀ C₀ τ T (gain*h) M gain lo hi s z ψ →
    ∃ w, Calibration.Delivered f A E δ B M K gain T lo hi h ψ (Q (z s.stop)) w

theorem Calibrated.train (hp : Calibrated dom c p I Y f E δ B θ J ι₀ C₀ τ T M gain h C duration Q)
    {φ : Fin n → ℝ → ℝ}
    (hs : ∀ i, Tiled f A E δ B K θ J ι₀ C₀ τ T (gain*h) M gain lo hi (σ i) (P i) (φ i)) :
    Mesh.Kick dom c Y I.φ Q (-duration) duration ∧ Mesh.PassageBounds dom Q σ P h C ∧
    (∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (P i) W) ∧
    ∃ w : Fin n → Calibration.Wall L, ∀ i, Calibration.Delivered f A E δ B M K gain T lo hi h
      (φ i) (Q (P i (σ i).stop)) (w i) := by
  choose w hw using fun i => hp.deliver (hs i)
  obtain ⟨hb,ht⟩ := hp.toPacketPassage.train (fun i => (hs i).incident)
  exact ⟨hp.kick,hb,ht,w,hw⟩

/-- All sufficiently fine meshes admit the same estimate, independently
of the lengths of the two applied words or of the number of slots. -/
theorem calibrated (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hB : 0 ≤ B) (hT : 0 < T) (hM : 0 < M) (hg : 0 < gain) (hf : ∀ y, |f.k y| ≤ M) :
    ∃ C₁ ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
        {r : ℝ} {J : Inlet.Band p r} {J₀ U : Set ℝ}
        {C₀ : Inlet.Fibre p r → Prop} {m : Cut.OutwardLift p Y} {w : Wall L U}
        {A₁ A₂ : List (Action w f (interior A))} {α θ τ N C : ℝ}
        {F : Finset (Probe I)} {b₀ : ↥F → ℝ}
        (a : Applied dom p I Y f θ J J₀ C₀ m A₁ A₂ α b₀ τ T (gain*h) M N),
      C₁ ≤ C → Calibrated dom c p I Y f E δ B θ J J₀ C₀ τ T M gain h C
        ((α+1)*T*(gain*h)) (a.v.operator dom.isOpen) := by
  obtain ⟨X,hX,hp⟩ := packet_passage tube dom hB hT hM hg
  refine ⟨X,hX,?_⟩
  filter_upwards [hp,self_mem_nhdsWithin] with h he hh
  intro c p I Y r J J₀ U C₀ m w A₁ A₂ α θ τ N C F b₀ a hc
  exact ⟨he a.executes a.thin hc,fun ht =>
    tiled_delivery a.executes a.selects hh rfl hf ht⟩

end

end SingleControl.SignedRealization
