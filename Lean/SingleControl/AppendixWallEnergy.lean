module
public import SingleControl.AppendixWallSparse
public import SingleControl.JointWallForce

/-! # Sparse realization with energy initial data after a common free delay -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {Y : H (interior A)} {v : H1 (interior A)} {I : S → Inputs (interior A) T}

variable {f : Frame L} {tube : Tube f A E δ} {m n : ℕ} {P : Type} [TopologicalSpace P]
  {χ : Fin m → ℝ → ℝ} {q : Fin m → Switched.Stream} {B : Program P m}
  {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

/-- The control and the background on the right are measured in elapsed
time after τ. The prefix solves the unforced-wall energy problem for the
same initial state and the original body force. -/
theorem sparse_energy [CompactSpace S] {Q : ℝ → ℝ} {τ : ℝ}
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ) (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ∀ j, ContDiff ℝ ∞ (χ j)) (hper : ∀ j, Function.Periodic (χ j) L)
    (hg : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2))
    (hoff : ∀ p j t, t ∉ Ioc x y → B.g p j t = 0) (hπ : Continuous π)
    (h : Background (interior A) b T a g)
    {u : S → Solenoidal (interior A)} {F₀ : S → Lp (H (interior A)) 2 (time (τ+T))}
    (hu : Continuous u) (hf : Continuous F₀)
    (hτ : 0 < τ) (hx : 0 < x) (hxy : x < y) (hy : y < b) (ht : b < T) :
    ∃ (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T)),
      Continuous w ∧ Continuous F ∧ (∀ k, Reset.Gap 1 τ (F₀ k) (u k) (w k)) ∧
      (∀ k, ⇑(F k) =ᵐ[time T] fun t => F₀ k (τ+t)) ∧ Sparse dom tube Q χ B π h w F x y := by
  have hT := ((hx.trans hxy).trans hy).trans ht
  obtain ⟨W,hW⟩ := Reset.initial_continuous dom one_pos hτ (le_add_of_nonneg_right hT.le)
  obtain ⟨J,hJ⟩ := JointWall.restrict_drive (interior A) hτ.le hT.le le_rfl
  let w := fun k => W (u k,F₀ k)
  let F := fun k => J (F₀ k)
  have hw : Continuous w := W.continuous.comp (hu.prodMk hf)
  have hF : Continuous F := J.continuous.comp hf
  exact ⟨w,F,hw,hF,fun k => hW (u k,F₀ k),fun k => hJ (F₀ k),sparse_main band tube dom hq hp h₀
    hφ hper hg hoff hπ h hw hF hx hxy hy ht⟩

/-- In the specialization to one scalar wall trace, the same total
coefficient realizes both components of the prescribed data. -/
theorem same_profile {ι : Type*} [Fintype ι] (S : ι → Slot)
    (a : ℝ → ℝ) (p : Switched.Stream) (t : ℝ) :
    excitation (fun t => a t • p.ψ) S (fun _ => p) t = (a + train S) t • p.ψ := by
  rw [excitation,Pi.add_apply,train,add_smul,Finset.sum_smul]

end SingleControl.AppendixWall
