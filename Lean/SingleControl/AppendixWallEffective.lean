module
public import SingleControl.AppendixWallCorrectionLimit

/-! # The time-dependent closed cone on an arbitrary smooth bounded planar wall -/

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

variable {D : P → Correction L T} {J J' : Set ℝ}

/-- The limiting state is specified by the variational equation, with
a separately prescribed square-integrable trace correction. -/
def Realized (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (Q φ : ℝ → ℝ)
    (a : S → ℝ → ℝ) (π : S → P) (J : Set ℝ) (D : P → Correction L T)
    (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T)) : Prop :=
  ∃ (s q : Switched.Stream) (v : H1 (interior A)) (K N b x y : ℝ)
    (l : VelocityInterpolation (interior A) K) (I : S → Inputs (interior A) T)
    (Z : S → X (interior A))
    (h : Background (interior A) b T a (fun k t => a k t • q.ψ)),
    0 < x ∧ x < y ∧ y < b ∧ b < T ∧
    s.Harmonic (interior A) ∧ f.flux (Extension.field s.ψ) = Q ∧
    (∀ a t r, normalSignal dom s a t (f.point r) = a t * Q r) ∧
    (∀ t, q.ψ (f.point t) = φ t) ∧ curlJet (interior A) v.val = 0 ∧
    ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] (fun x => vector (Extension.field s.ψ x)) ∧
    Ready dom h w F (v.val 0) N I ∧ Continuous Z ∧
    (∀ k, Corrected tube dom l (I k) (D (π k)) (Z k)) ∧ Controlled dom s q a π J w F Z x y

/-- Full-wall version of the final approximation in the appendix. The common free
interval yields uniform approximation in X, hence also in the energy norm. -/
theorem pos_effective [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P]
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ)
    (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hπ : Continuous π) (hd : Continuous D) (he : InCone Q φ D)
    (hJ : IsCompact J') (hi : J' ⊆ Ioo 0 T)
    (hoff : ∀ p, ∀ᵐ t ∂time T, t ∉ J' → D p t = 0)
    (ha : Cone.Background T T J a) (hw : Continuous w) (hf : Continuous F) (hT : 0 < T) :
    Realized tube dom Q φ a π J D w F := by
  have hj := ha.inner
  rw [sub_self] at hj
  obtain ⟨x,y,hx,hxy,hyt,hsupp⟩ :=
    Cone.Passive.compact_window hT (ha.compact.union hJ) (union_subset hj hi)
  obtain ⟨b,hy,ht⟩ := exists_between hyt
  have hd' (p) : ∀ᵐ t ∂time T, t ∉ Ioc x y → D p t = 0 := by
    filter_upwards [hoff p] with t ht
    exact fun ho => ht fun hz => ho (Ioo_subset_Ioc_self (hsupp (Or.inr hz)))
  have h₁ (k) (t : ℝ) (ht : b ≤ t) : a k t = 0 :=
    Function.notMem_support.mp fun hn =>
      ((hsupp (Or.inl (ha.common k (subset_tsupport _ hn)))).2.trans hy).not_ge ht
  obtain ⟨s,hs,heq⟩ := primitive_lift band dom hq hp h₀
  obtain ⟨v,M,hc,hv,hm⟩ := stream_multiplier dom s hs
  obtain ⟨q,_,hq'⟩ := band.harmonic_lift dom hper hφ
  have h := scalar_background (Ω := interior A) q ha h₁
  refine (prepare dom h hw hf ((hx.trans hxy).trans hy) hv).elim ?_
  intro N hN
  refine hN.elim ?_
  intro I hI
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  refine (hI.controlled band tube l hc hv hm heq hq' hφ hper hπ hd he hd' ha hx hxy hy ht).elim ?_
  intro Z hZ
  refine ⟨s,q,v,K,N,b,x,y,l,I,Z,h,hx,hxy,hy,ht,hs,heq,fun a t r => ?_,hq',hc,hv,hI,hZ⟩
  rw [normal dom tube,heq]

end SingleControl.AppendixWall
