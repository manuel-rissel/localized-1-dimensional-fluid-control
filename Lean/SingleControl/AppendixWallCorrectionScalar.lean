module
public import SingleControl.AppendixWallCorrectionPhysical
public import SingleControl.ConeSignals

/-! # Common support, exact integral and uniform control of primitives -/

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
  {v : H1 (interior A)} {I : S → Inputs (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : Frame L} {tube : Tube f A E δ}
  {m n : ℕ} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ} {q : Switched.Stream}
  {B : Program P m} {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

variable {J : Set ℝ} {c : P → ℝ → ℝ} {Ω : Set Plane}

theorem scalar_background (q : Switched.Stream) (ha : Cone.Background T T J a)
    (hoff : ∀ k t, b ≤ t → a k t = 0) :
    Background Ω b T a (fun k t => a k t • q.ψ) := by
  have hc : Continuous (fun z : S × ℝ => a z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using ha.joint 0
  have hd : Continuous (fun z : S × ℝ => deriv (a z.1) z.2) := by
    simpa only [iteratedDeriv_one] using ha.joint 1
  have hs (k) : ContDiff ℝ ∞ (Function.uncurry (fun t => a k t • q.ψ)) :=
    ((ha.valid k).smooth.comp contDiff_fst).smul (q.smooth.comp contDiff_snd)
  refine ⟨hc,hs,(hc.comp continuous_fst).smul (q.smooth.continuous.comp continuous_snd),?_,?_,?_⟩
  · apply ((hc.comp continuous_fst).smul
      ((q.smooth.continuous_fderiv (by simp)).comp continuous_snd)).congr
    intro z
    exact ((q.smooth.differentiable (by simp) _).hasFDerivAt.const_smul _).fderiv.symm
  · apply ((hd.comp continuous_fst).smul (q.smooth.continuous.comp continuous_snd)).congr
    rintro ⟨⟨k,t⟩,x⟩
    exact (((ha.valid k).smooth.differentiable (by simp) t).hasDerivAt.smul_const
      (q.ψ x)).unique (smooth_time (hs k) t x)
  · intro k t ht
    exact ⟨hoff k t ht.1,fun _ _ => by rw [hoff k t ht.1,zero_smul];rfl⟩

theorem Increment.add (h : Increment T x y ε c) (ha : Cone.Background T T J a)
    (hπ : Continuous π) (hx : 0 < x) (hy : y < T) :
    Cone.Background T T (J ∪ Icc x y) (fun k => a k + c (π k)) ∧
      (∀ k, primitive (a k + c (π k)) T = primitive (a k) T) ∧
      ∀ k t, |primitive (a k + c (π k)) t - primitive (a k) t| < ε := by
  have hi : J ∪ Icc x y ⊆ Ioo (T-T) T :=
    union_subset ha.inner (by rw [sub_self]; exact fun _ ht => ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩)
  have hS k := (tsupport_add (a k) (c (π k))).trans (union_subset_union
    (ha.common k) (h.2 (π k)).2.1)
  have hK := ha.compact.union (isCompact_Icc (a := x) (b := y))
  have hp (k) (t : ℝ) : primitive (a k + c (π k)) t = primitive (a k) t + primitive (c (π k)) t :=
    intervalIntegral.integral_add ((ha.valid k).smooth.continuous.intervalIntegrable 0 t)
      ((h.2 (π k)).1.continuous.intervalIntegrable 0 t)
  refine ⟨⟨fun k => ⟨(ha.valid k).smooth.add (h.2 (π k)).1,
    hK.of_isClosed_subset (isClosed_tsupport _) (hS k),(hS k).trans hi⟩,hK,hi,hS,?_⟩,?_,?_⟩
  · intro n
    apply ((ha.joint n).add ((h.1 n).comp
      ((hπ.comp continuous_fst).prodMk continuous_snd))).congr
    rintro ⟨k,t⟩
    have h₁ : ContDiff ℝ n (a k) := (ha.valid k).smooth.of_le (by simp)
    have h₂ : ContDiff ℝ n (c (π k)) := (h.2 (π k)).1.of_le (by simp)
    exact (iteratedDeriv_add (h₁.contDiffAt (x := t)) h₂.contDiffAt).symm
  · intro k
    rw [hp,(h.2 (π k)).2.2.1,add_zero]
  · intro k t
    rw [hp,add_sub_cancel_left]
    exact (h.2 (π k)).2.2.2 t

end SingleControl.AppendixWall
