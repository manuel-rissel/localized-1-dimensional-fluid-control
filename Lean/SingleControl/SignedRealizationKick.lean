module
public import SingleControl.SignedRealizationSchedule

/-! # Physical kicks on signed packets -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}

variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}

variable {m : Cut.OutwardLift p Y} {I : Law p} {ℓ ℓ' : ℝ}
  {A A' : List (Action (I.wall a₀ B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}

theorem advance_continuous (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (P : List (Probe I × ℝ)) :
    Continuous (advance dom p P) := by
  induction P with
  | nil => exact continuous_id
  | cons k P ih =>
    obtain ⟨k,t⟩ := k
    exact (motion dom p k).joint.continuous.comp (continuous_const.prodMk ih)

/-- The action list is in forward execution order. The probes are in
the backward order supplied by schedule. -/
def before_cut (dom : Domain Ω Γ) (p : Densities c) {I : Law p}
    (A : List (Action w f Ω)) (P : List (Probe I × ℝ)) :=
  forward_waves A ∘ advance dom p P

def transport (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (ℓ : ℝ)
    (A : List (Action w f Ω)) (P : List (Probe I × ℝ)) :=
  m.flow.Φ ℓ ∘ before_cut dom p A P

def survivors (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (ℓ : ℝ)
    (A : List (Action w f Ω)) (P : List (Probe I × ℝ)) :=
  (before_cut dom p A P) ⁻¹' Cut.initial m.flow Ω ℓ

theorem initial_iff (m : Cut.OutwardLift p Y) (ℓ : ℝ) (x : Plane) :
    m.flow.Φ ℓ x ∈ Cut.finalSet m.flow Ω ℓ ↔ x ∈ Cut.initial m.flow Ω ℓ := by
  refine ⟨fun hx => ?_,Cut.forward m.flow⟩
  have h := Cut.backward m.flow hx
  rwa [← m.flow.add,neg_add_cancel,m.flow.identity] at h

theorem transport_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y)
    (he : eligible P)
    (hp : path_clear dom p (waves A.reverse '' Cut.initial m.flow (closure Ω) ℓ) P) :
    ∃ v : Cut.Passage Ω, Transports v (transport dom m ℓ A P) (survivors dom m ℓ A P) ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-ℓ) ℓ := by
  obtain ⟨v,hv,hv',hk⟩ := collar_kick hY b hcut hℓ hs he hp
  refine ⟨v,⟨(m.flow.spatial ℓ).continuous.comp
    ((forward_waves_continuous A).comp (advance_continuous dom p P)),?_,?_,?_,?_⟩,hk⟩
  · intro x
    rw [hv',transport,before_cut]
    simp only [Function.comp_apply,← m.flow.add,neg_add_cancel,m.flow.identity,
      waves_left,walk_advance]
  · intro x
    rw [hv',transport,before_cut]
    simp only [Function.comp_apply,advance_walk,waves_right,← m.flow.add,
      add_neg_cancel,m.flow.identity]
  · intro x
    rw [hv]
    exact initial_iff m ℓ _
  rw [hv]
  exact Cut.terminal_sub m.flow hℓ.le

theorem first_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y) :
    ∃ v : Cut.Passage Ω, Transports v (m.flow.Φ ℓ ∘ forward_waves A)
      ((forward_waves A) ⁻¹' Cut.initial m.flow Ω ℓ) ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-ℓ) ℓ :=
  transport_kick (P := ([] : List (Probe I × ℝ))) hY b hcut hℓ hs
    (by simp [eligible]) (by simp [path_clear])

theorem both_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y)
    (hs' : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ', ∃ y, Walk (-1) (inlet c)ᶜ A'.reverse x y)
    (he : eligible P)
    (hp : path_clear dom p (waves A'.reverse '' Cut.initial m.flow (closure Ω) ℓ') P) :
    let F := m.flow.Φ ℓ ∘ forward_waves A
    ∃ v : Cut.Passage Ω, Transports v (transport dom m ℓ' A' P ∘ F)
      ((forward_waves A) ⁻¹' Cut.initial m.flow Ω ℓ ∩ F ⁻¹' survivors dom m ℓ' A' P) ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-(ℓ+ℓ')) (ℓ+ℓ') := by
  obtain ⟨u,hu,hk⟩ := first_kick hY b hcut hℓ hs
  obtain ⟨v,hv,hk'⟩ := transport_kick hY b hcut hℓ' hs' he hp
  refine ⟨chain u v,hu.comp hv,?_⟩
  intro a d T η ε
  exact chain_kick hk hk'

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}

variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}

variable {m : Cut.OutwardLift p Y} {I : Law p} {ℓ ℓ' : ℝ}
  {A A' : List (Action (I.wall a₀ B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}

open WavePacket WavePacket.Word
variable {Q : List (Action w f Ω)} {W : List (Leg U)} {K₀ : Set ℝ}
  {M h N κ e u₀ d : ℝ} {i : Inlet.Fibre p t} {x y : Plane} {T : Plane → Prop}

theorem robust_forward (dom : Domain Ω Γ)
    (hr : SignedRealization.Realizes I B K₀ R h N M κ e W Q)
    (hu : u₀ ∈ K₀) (hd : d ∈ Ioc 0 (R/8)) (hx : dist x (site B i u₀ d) ≤ N*h)
    (hy : OnBranch B U i R h x {y}) (ht : PacketCut.Robust (weights I B i u₀,u₀) W y κ e T) :
    Walk 1 (inlet c)ᶜ Q x (forward_waves Q x) ∧
      dist (forward_waves Q x) (site B i u₀ d) ≤ M*h ∧
      OnBranch B U i R h (forward_waves Q x) {z | T z} := by
  obtain ⟨z,hz,hz'⟩ := hr i u₀ hu d hd x hx y hy false T ht
  have he : forward_waves Q x = z := hz.finish
  rw [he]
  exact ⟨hz.mono (fun _ h => off_inlet dom c h.1),hz.ends.2.2.1,hz'⟩

theorem robust_backward (dom : Domain Ω Γ)
    (hr : SignedRealization.Realizes I B K₀ R h N M κ e W Q)
    (hu : u₀ ∈ K₀) (hd : d ∈ Ioc 0 (R/8)) (hx : dist x (site B i u₀ d) ≤ N*h)
    (hy : OnBranch B U i R h x {y})
    (ht : PacketCut.Robust (weights I B i u₀,u₀) (PacketCut.inverse W) y κ e T) :
    Walk (-1) (inlet c)ᶜ Q.reverse x (waves Q.reverse x) ∧
      dist (waves Q.reverse x) (site B i u₀ d) ≤ M*h ∧
      OnBranch B U i R h (waves Q.reverse x) {z | T z} := by
  obtain ⟨z,hz,hz'⟩ := hr i u₀ hu d hd x hx y hy true T ht
  have he : waves Q.reverse x = z := hz.finish
  rw [he]
  exact ⟨hz.mono (fun _ h => off_inlet dom c h.1),hz.ends.2.2.1,hz'⟩

/-- Clearance may be checked separately in the modeled collars and in
the rest of the closed domain. No prescription is imposed on that split. -/
theorem combine_clear {D : Set Plane}
    (h : ∀ x ∈ C, x ∈ D → Walk (-1) (inlet c)ᶜ Q.reverse x (waves Q.reverse x))
    (h' : ∀ x ∈ C, x ∉ D → Walk (-1) (inlet c)ᶜ Q.reverse x (waves Q.reverse x)) :
    ∀ x ∈ C, ∃ y, Walk (-1) (inlet c)ᶜ Q.reverse x y :=
  fun x hx => ⟨waves Q.reverse x,Classical.byCases (h x hx) (h' x hx)⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}

variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}

variable {m : Cut.OutwardLift p Y} {I : Law p} {ℓ ℓ' : ℝ}
  {A A' : List (Action (I.wall a₀ B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}

variable {F : Finset (Probe I)} {i : Inlet.Fibre p t} {v₀ : ℝ}
    {D₀ : Set ℝ} {a₁ : Persistent dom B F D₀}

/-- A physical impulse agrees in duality with the forward map on the
surviving initial particles. Its operator norm is at most one. -/
def Impulse (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p)
    (D : Set Plane) (G : Plane → Plane) (ℓ : ℝ) : Prop :=
  ∃ Q : Scalar Ω →L[ℝ] Scalar Ω, ‖Q‖ ≤ 1 ∧ Mesh.Kick dom c Y I.φ Q (-ℓ) ℓ ∧
    ∀ z : Scalar Ω, ∀ g : Plane → ℝ,
      (∫ x in Ω, Q z x * g x) = ∫ x in D, z x * g (G x)

theorem transports_impulse {G : Plane → Plane}
    (h : Transports v G D) (hk : Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-ℓ) ℓ) :
    Impulse dom p Y I D G ℓ :=
  ⟨v.operator dom.isOpen,v.op_norm dom.isOpen,hk,h.pair dom.isOpen⟩

theorem one_impulse (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y) :
    Impulse dom p Y I (forward_waves A ⁻¹' Cut.initial m.flow Ω ℓ)
      (m.flow.Φ ℓ ∘ forward_waves A) ℓ := by
  obtain ⟨_,hu,hk⟩ := first_kick hY b hcut hℓ hs
  exact transports_impulse hu hk

/-- The first cut uses time αH and the second uses H. Probe times are
H times the positive coefficients chosen in the scaled separation model. -/
theorem two_impulse [Live I B i D₀] (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) {H α d r N m₀ : ℝ} (hH : 0 < H)
    {K₀ : Set ℝ} {q : Window B D₀ v₀} {β : ↥F → ℝ}
    (hr : (q.data a₁ i).Ready K₀ α β d r N m₀)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) (α*H), ∃ y,
      Walk (-1) (inlet c)ᶜ A.reverse x y)
    (hs' : ∀ x ∈ Cut.initial m.flow (closure Ω) H, ∃ y,
      Walk (-1) (inlet c)ᶜ A'.reverse x y)
    (hc : path_clear dom p (waves A'.reverse '' Cut.initial m.flow (closure Ω) H)
      (schedule F β H)) :
    let G := m.flow.Φ (α*H) ∘ forward_waves A
    let P := schedule F β H
    Impulse dom p Y I ((forward_waves A) ⁻¹' Cut.initial m.flow Ω (α*H) ∩
      G ⁻¹' survivors dom m H A' P) (transport dom m H A' P ∘ G) (α*H + H) := by
  obtain ⟨_,ht,hk⟩ := both_kick hY b hcut (mul_pos hr.ap hH) hH hs hs'
    (schedule_ready a₁ q hr hH.le) hc
  exact transports_impulse ht hk

end

end SingleControl.SignedRealization
