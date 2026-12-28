module
public import SingleControl.Theorems.JointLimitTracks

/-! # The fixed-angle nonlinear solution for the full finite list -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U] {W G : List (Leg q.levels)}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}



open SingleControl.Calibration

variable {s K₁ η ε : ℝ} {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  {ℓ : VelocityInterpolation (interior Ω) K₁}
  {X : C(K₃,Solenoidal (interior Ω))} {F₀ : C(K₃,Reset.Drive (interior Ω) S)}
  {α₀ α₁ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {I₀ : Set ℝ}
  {U₀ : P → Lp ℝ 2 (time S)} {Z₀ : P → ι → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior Ω) →L[ℝ] H (interior Ω)}
  {D₀ : P → Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}
  {H : ℝ}

namespace JointClock
variable {C : JointClock plan W G T D S a₀ b₁}
variable {D₁ : Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}

theorem Runs.limit (z : Runs C ℓ s X F₀ α₀ β₀ U₀ η ε)
    (ha : 0 < a₀) (hab : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hU : Varies α₀ U₀) (hD : ∀ k, Channel v₀.Y₀ (α₁ k) (U₀ k) (D₀ k) H)
    (hβ : ∀ i k, Continuous (β₀ i k))
    (hR : ∀ k i, ⇑(Z₀ k i) =ᵐ[time S] (Ioc a₀ b₁).indicator (β₀ i k))
    (hM : ∀ w : Scalar (interior Ω), ⇑(M₀ w) =ᵐ[volume.restrict (interior Ω)]
      fun x => w x • vector (drift dom m α b₀ T gain x))
    (h₁ : Transported D₁ (window a₀ b₁ (meanShift gain b T) M₀ v₀.M))
    (i : ℕ → ℕ) (hi : Tendsto i atTop atTop)
    (u : ℕ → K₃ × P) (v : K₃ × P) (hv : AlongList X F₀ α₀ β₀ a₀ b₁ u v)
    (ans : SlotAnswer tube dom ℓ s (X v.1) (F₀ v.1) v₀.q C.limit.y (U₀ v.2) (Z₀ v.2)
      (D₀ v.2) D₁ C.limit.e) :
    Tendsto (fun n => (z.run (i n)).Z (u n)) atTop (𝓝 ans.endValue) := by
  have hu := Calibration.approach (fun n => (z.run (i n)).close (u n))
    (z.small.comp (C.limit.mesh.comp hi)) (hU (fun n => (u n).2) v.2 hv.drift)
  exact (C.subseq hi).measure_limit
    (β' := fun k n => β₀ k (u n).2) (β := fun k => β₀ k v.2)
    ans (fun n => (z.run (i n)).reading (u n)) (ha.trans (hab.trans hb)) hs
    ha.le (hb.trans hs).le (hD v.2) (hR v.2) hM h₁ z.first z.second
    (fun k => hβ k v.2) hv.scalar hv.start hv.drive hu

theorem Runs.round (z : Runs C ℓ s X F₀ α₀ β₀ U₀ η ε)
    (ha : 0 < a₀) (hab : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hU : Varies α₀ U₀) (hD : ∀ k, Channel v₀.Y₀ (α₁ k) (U₀ k) (D₀ k) H)
    (hoff : ∀ k t, s ≤ t → α₁ k t = 0)
    (hβ : ∀ i k, Continuous (β₀ i k))
    (hR : ∀ k i, ⇑(Z₀ k i) =ᵐ[time S] (Ioc a₀ b₁).indicator (β₀ i k))
    (hM : ∀ w : Scalar (interior Ω), ⇑(M₀ w) =ᵐ[volume.restrict (interior Ω)]
      fun x => w x • vector (drift dom m α b₀ T gain x)) :
    Nonempty (SlotRound tube dom ℓ a₀ b₁ s (meanShift gain b T) X F₀ v₀.q C.limit.y v₀.Y₀
      I.φ α₀ β₀ U₀ Z₀ D₀ M₀ v₀.M η ε
      (correctionConstant gain M B₂ J r R * T * Real.sqrt L)) := by
  obtain ⟨D₁,h₁⟩ := Calibration.window_exists S a₀ b₁ (meanShift gain b T) M₀ v₀.M
  let sol (v : K₃ × P) := (slot_answer_exists tube dom ℓ (X v.1) (F₀ v.1)
    v₀.q C.limit.y C.limit.e hb (ha.trans (hab.trans hb)) hs (hD v.2) h₁
      (hoff v.2) (hR v.2)).some
  exact ⟨⟨C.limit.e,C.limit.norm,D₁,h₁,sol,fun n => (z.run n).Z,
    fun n => (z.run n).trial,
    fun i hi u v hv => z.limit ha hab hb hs hU hD hβ hR hM h₁ i hi u v hv (sol v)⟩⟩

end JointClock
end SingleControl.SignedRealization
