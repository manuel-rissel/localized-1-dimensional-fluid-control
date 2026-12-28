module
public import SingleControl.AppendixWallEnergy
import SingleControl.PulseBackgroundWall
import Planar.WallData.Smooth

/-! # Sparse pulses with backgrounds given in arclength

A single spatial extension works for the entire parameter family. It
preserves zero slices, so the same time support works before and after
extension. Only first derivatives need vary jointly with the parameter.
-/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral

variable {A Γ E : Set Plane} {T b L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {G : S → ℝ → ℝ → ℝ} {f : Frame L}

/-- Intrinsic scalar traces on a circuit of length L and an independent
normal amplitude. Both vanish on the common free terminal interval. -/
structure ArclengthBackground (L b T : ℝ) (a : S → ℝ → ℝ) (G : S → ℝ → ℝ → ℝ) : Prop where
  amplitude : Continuous (fun z : S × ℝ => a z.1 z.2)
  smooth : ∀ k, ContDiff ℝ ∞ (Function.uncurry (G k))
  periodic : ∀ k t, Function.Periodic (G k t) L
  value : Continuous (fun z : (S × ℝ) × ℝ => G z.1.1 z.1.2 z.2)
  space : Continuous (fun z : (S × ℝ) × ℝ => deriv (G z.1.1 z.1.2) z.2)
  time : Continuous (fun z : (S × ℝ) × ℝ => deriv (fun t => G z.1.1 t z.2) z.1.2)
  free : ∀ k t, t ∈ Icc b T → a k t = 0 ∧ ∀ r, G k t r = 0

/-- The ambient background recovers the prescribed trace pointwise on the
given frame and vanishes identically at every time with zero trace. -/
theorem ArclengthBackground.extend (h : ArclengthBackground L b T a G)
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ) :
    ∃ g : S → ℝ → Plane → ℝ, Background (interior A) b T a g ∧
      (∀ k t r, g k t (f.point r) = G k t r) ∧ (∀ k t, G k t = 0 → g k t = 0) := by
  obtain ⟨c,e,_,hL,hc,_⟩ := ExtensionBounds.registered_extension tube dom
  let g := fun k t => e.apply (G k t)
  have hs (k) : ContDiff ℝ ∞ (Function.uncurry (g k)) :=
    ExtensionBounds.time_smooth e.formula (h.smooth k)
  have hj := e.formula.joint (f := fun z : S × ℝ => G z.1 z.2)
    (fun z => ExtensionBounds.smooth_profile (h.smooth z.1) z.2) h.value h.space
  have hz (k t) (he : G k t = 0) : g k t = 0 := by
    unfold g
    rw [he,ExtensionBounds.zero e.formula]
  refine ⟨g,⟨h.amplitude,hs,hj.continuous,hj.first,?_,?_⟩,?_,hz⟩
  · let D (z : S × ℝ) (r : ℝ) := deriv (fun t => G z.1 t r) z.2
    refine (e.formula.continuous (f := D) h.time).congr ?_
    rintro ⟨⟨k,t⟩,x⟩
    have hd := e.formula.dtime (g := G k) (g' := D (k,t)) (t := t)
      (fun r => ((Planar.WallData.partial_time (h.smooth k)).1 r t).hasDerivAt) x
    exact hd.unique (smooth_time (hs k) t x)
  · intro k t ht
    obtain ⟨ha,hg⟩ := h.free k t ht
    exact ⟨ha,fun x _ => congrFun (hz k t (funext hg)) x⟩
  · intro k t r
    rw [← hc]
    exact e.right _ (hL.symm ▸ h.periodic k t) r

variable {m : ℕ} {P : Type} [TopologicalSpace P] {χ : Fin m → ℝ → ℝ}
  {B : Program P m} {π : S → P}

/-- Theorem A.7 with energy data and intrinsic periodic wall backgrounds.
The extension is constructed before the initial free evolution and the
common choice of the disjoint pulse schedules. -/
theorem sparse_energy_arclength [CompactSpace S] {Q : ℝ → ℝ} {τ : ℝ}
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ) (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ∀ j, ContDiff ℝ ∞ (χ j)) (hper : ∀ j, Function.Periodic (χ j) L)
    (hg : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2))
    (hoff : ∀ p j t, t ∉ Ioc x y → B.g p j t = 0) (hπ : Continuous π)
    (h : ArclengthBackground L b T a G)
    {u : S → Solenoidal (interior A)} {F₀ : S → Lp (H (interior A)) 2 (time (τ+T))}
    (hu : Continuous u) (hf : Continuous F₀)
    (hτ : 0 < τ) (hx : 0 < x) (hxy : x < y) (hy : y < b) (ht : b < T) :
    ∃ (g : S → ℝ → Plane → ℝ) (H₀ : Background (interior A) b T a g),
      (∀ k t r, g k t (f.point r) = G k t r) ∧ (∀ k t, G k t = 0 → g k t = 0) ∧
      ∃ (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T)),
        Continuous w ∧ Continuous F ∧ (∀ k, Reset.Gap 1 τ (F₀ k) (u k) (w k)) ∧
        (∀ k, ⇑(F k) =ᵐ[time T] fun t => F₀ k (τ+t)) ∧ Sparse dom tube Q χ B π H₀ w F x y := by
  obtain ⟨g,H₀,he,hz⟩ := h.extend tube dom
  exact ⟨g,H₀,he,hz,sparse_energy band tube dom hq hp h₀ hφ hper hg hoff hπ H₀ hu hf
    hτ hx hxy hy ht⟩

end SingleControl.AppendixWall
