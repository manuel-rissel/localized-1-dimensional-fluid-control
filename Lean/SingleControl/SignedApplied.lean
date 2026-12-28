module
public import SingleControl.SignedDelivered
public import SingleControl.SignedCleared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A calibrated train with one physical impulse and one survival map -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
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
    (p : Densities c) (Y : H (interior A)) (f : Frame L) (E : Set Plane)
    (δ B θ : ℝ) (J : Inlet.Band p r) (I : Set ℝ) (C₀ : Inlet.Fibre p r → Prop)
    (τ T M gain h C duration : ℝ) (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) : Prop
    extends PacketPassage dom c p Y f E δ B T (gain*h) h C duration Q where
  deliver : ∀ {s z ψ K lo hi}, Tiled f A E δ B K θ J I C₀ τ T (gain*h) M gain lo hi s z ψ →
    ∃ w, Calibration.Delivered f A E δ B M K gain T lo hi h ψ (Q (z s.stop)) w

theorem Calibrated.train (hp : Calibrated dom c p Y f E δ B θ J ι₀ C₀ τ T M gain h C duration Q)
    {φ : Fin n → ℝ → ℝ}
    (hs : ∀ i, Tiled f A E δ B K θ J ι₀ C₀ τ T (gain*h) M gain lo hi (σ i) (P i) (φ i)) :
    Mesh.Kick dom c Y p.u Q (-duration) duration ∧ Mesh.PassageBounds dom Q σ P h C ∧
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
      ∀ {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
        {r : ℝ} {J : Inlet.Band p r} {I U V : Set ℝ}
        {C₀ : Inlet.Fibre p r → Prop} {m : Cut.OutwardLift p Y} {w : Wall L U}
        {A₁ A₂ : List (Action w f (interior A))} {α θ τ N C : ℝ}
        {F : Finset (Separate.Probe V)} {b₀ : ↥F → ℝ}
        (a : Applied dom p Y f θ J I C₀ m A₁ A₂ α b₀ τ T (gain*h) M N),
      C₁ ≤ C → Calibrated dom c p Y f E δ B θ J I C₀ τ T M gain h C
        ((α+1)*T*(gain*h)) (a.v.operator dom.isOpen) := by
  obtain ⟨X,hX,hp⟩ := packet_passage tube dom hB hT hM hg
  refine ⟨X,hX,?_⟩
  filter_upwards [hp,self_mem_nhdsWithin] with h he hh
  intro c p Y r J I U V C₀ m w A₁ A₂ α θ τ N C F b₀ a hc
  exact ⟨he a.executes a.thin hc,fun ht =>
    tiled_delivery a.executes a.selects hh rfl hf ht⟩

end SingleControl.Signed
