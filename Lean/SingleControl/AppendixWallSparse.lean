module
public import SingleControl.AppendixWallSchedule

/-! # Sparse realization with arbitrary normal profile and distinct scalar traces -/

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

theorem normal (dom : Domain (interior A) Γ) (tube : Tube f A E δ)
    (s : Switched.Stream) (a : ℝ → ℝ) (t r : ℝ) :
    normalSignal dom s a t (f.point r) = a t * f.flux (Extension.field s.ψ) r := by
  obtain ⟨w⟩ := Planar.ArcControl.WallMotion.exists_motion dom
  have hx : f.point r ∈ frontier (interior A) := by
    rw [tube.wall_interior,tube.wall]
    exact mem_range_self _
  have he : WallDepth.wallNormal dom (f.point r) = vector (f.n r) :=
    ((w.wall _ hx).2).symm.trans (frame_normal tube w r).symm
  have hf : fderiv ℝ (a t • s.ψ) (f.point r) = a t • fderiv ℝ s.ψ (f.point r) :=
    ((s.smooth.differentiable (by simp) _).hasFDerivAt.const_smul (a t)).fderiv
  rw [normalSignal,Planar.WallData.normal,he]
  simp [Planar.WallData.stream,Spatial.gradient,hf,Frame.flux,dot,vector,Extension.field,
    PiLp.inner_apply,Fin.sum_univ_two]
  ring

/-- A single sequence works simultaneously on the entire parameter set S.
The program only sees π k. The output is compared in the full norm of X. -/
def Sparse (dom : Domain (interior A) Γ) (tube : Tube f A E δ) (Q : ℝ → ℝ)
    (χ : Fin m → ℝ → ℝ) (B : Program P m) (π : S → P)
    (h : Background (interior A) b T a g) (w : S → Scalar (interior A))
    (F : S → Lp (H (interior A)) 2 (time T)) (x y : ℝ) : Prop :=
  ∃ (s : Switched.Stream) (q : Fin m → Switched.Stream) (v : H1 (interior A))
    (K N : ℝ) (l : VelocityInterpolation (interior A) K)
    (I : S → Inputs (interior A) T) (Z : S → X (interior A)),
    s.Harmonic (interior A) ∧ f.flux (Extension.field s.ψ) = Q ∧
    (∀ a t r, normalSignal dom s a t (f.point r) = a t * Q r) ∧
    (∀ j t, (q j).ψ (f.point t) = χ j t) ∧
    curlJet (interior A) v.val = 0 ∧
    ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] (fun x => vector (Extension.field s.ψ x)) ∧
    Ready dom h w F (v.val 0) N I ∧ Continuous Z ∧
    (∀ k, Target tube (Extension.field s.ψ) χ (B.data (π k)) x y l (I k) (Z k)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ hr : 0 < (y-x)/n,
      Schedule B x y ((y-x)/n) hr n ε ∧
      ∀ k, Approximates dom s q (B.data (π k)) x ((y-x)/n) hr n
        (a k) (g k) (w k) (F k) (Z k) ε

/-- The sparse pulse theorem in viscosity-one variables after the common
free delay. All initial vorticities and body forces are allowed. -/
theorem sparse_main [CompactSpace S] {Q : ℝ → ℝ}
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ) (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ∀ j, ContDiff ℝ ∞ (χ j)) (hper : ∀ j, Function.Periodic (χ j) L)
    (hg : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2))
    (hoff : ∀ p j t, t ∉ Ioc x y → B.g p j t = 0) (hπ : Continuous π)
    (h : Background (interior A) b T a g) (hw : Continuous w) (hf : Continuous F)
    (hx : 0 < x) (hxy : x < y) (hy : y < b) (ht : b < T) :
    Sparse dom tube Q χ B π h w F x y := by
  obtain ⟨s,hs,he⟩ := primitive_lift band dom hq hp h₀
  obtain ⟨v,M,hc,hv,hm⟩ := stream_multiplier dom s hs
  choose q _ hq' using fun j => band.harmonic_lift dom (hper j) (hφ j)
  have hb := (hx.trans hxy).trans hy
  refine (prepare dom h hw hf hb hv).elim ?_
  intro N hN
  refine hN.elim ?_
  intro I hI
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  have hsol := packets band tube dom hm hφ hper
  refine (targets tube dom l hm.smooth hφ hper hπ hg hoff (hsol B.base)
    hI.family hI.admissible hb ht hy).elim ?_
  intro Z hZ
  refine ⟨s,q,v,K,N,l,I,Z,hs,he,fun a t r => ?_,hq',hc,hv,hI,hZ.1,hZ.2,fun ε hε => ?_⟩
  · rw [normal dom tube,he]
  have hc' := hI.convergence tube hc hv hm hq' hφ hper (fun k => hsol (B.data (π k)))
    hg hπ hx.le hb hy ht hε l hZ.1 hZ.2
  filter_upwards [fine_counts hxy _ ((schedule (y := y) B hx.le hε).and hc')] with n hn
  exact ⟨hn.1,hn.2.2.1 hn.1 n hn.2.1,hn.2.2.2 hn.1 n hn.2.1⟩

end SingleControl.AppendixWall
