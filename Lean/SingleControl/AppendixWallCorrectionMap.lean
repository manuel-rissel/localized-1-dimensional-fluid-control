module
public import SingleControl.AppendixWallCorrectionProgram
public import SingleControl.AppendixWallCorrectionFamily

/-! # Realizing a rough correction by close continuous families of effective endpoints -/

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

variable {D V₀ : P → Correction L T} {e : Fin m → Calibration.Wall L}
  {U : C(Correction L T × S,X (interior A))} {Y : Plane → Plane}

def SolvesCorrections (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (l : VelocityInterpolation (interior A) K) (I : S → Inputs (interior A) T)
    (D : S → Correction L T) (x y : ℝ) (U : C(Correction L T × S,X (interior A))) : Prop :=
  ∀ e k, Corrected tube dom l (I k) (Cone.Passive.cut x y (D k + e)) (U (e,k))

theorem SolvesCorrections.direct {G : S → Correction L T}
    (h : SolvesCorrections tube dom l I G x y U)
    (hoff : ∀ k, ∀ᵐ t ∂time T, t ∉ Ioc x y → G k t = 0) (k : S) :
    Corrected tube dom l (I k) (G k) (U (0,k)) := by
  have hz := h 0 k
  rw [add_zero,Cone.Passive.cut_eq _ (hoff k)] at hz
  exact hz

theorem SolvesCorrections.generated
    (h : SolvesCorrections tube dom l I (D ∘ π) x y U)
    (hY : f.flux Y = Q) (p : SumProgram B Q φ e V₀) (k : S) :
    Target tube Y (fun _ => φ) (B.data (π k)) x y l (I k) (U (V₀ (π k) - D (π k), k)) := by
  have hz := h (V₀ (π k) - D (π k)) k
  rw [Function.comp_apply,add_sub_cancel] at hz
  refine hz.elim fun w hw => hw.elim fun Z hZ => ?_
  exact ⟨_,_,w,Z,p.wall tube dom hY (π k),p.effective tube dom x y (π k),hZ⟩

theorem SolvesCorrections.targets [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P]
    (h : SolvesCorrections tube dom l I (D ∘ π) x y U)
    (hY : f.flux Y = Q) (hπ : Continuous π) (hc : Continuous D)
    (he : InCone Q φ D) (hε : 0 < ε) :
    ∃ (m : ℕ) (B : Program P m) (Z : S → X (interior A)),
      (∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2)) ∧ Continuous Z ∧
      (∀ k, Target tube Y (fun _ => φ) (B.data (π k)) x y l (I k) (Z k)) ∧
      ∀ k, ‖Z k - U (0,k)‖ < ε := by
  obtain ⟨r,hr,hr'⟩ := tolerance U hε
  obtain ⟨m,B,e,V₀,hV,hv⟩ := he.approximate hc hr
  exact ⟨m,B,_,hV.joint,U.continuous.comp ((((hV.cont.sub hc).comp hπ)).prodMk continuous_id),
    h.generated hY hV,fun k => hr' k _ (hv (π k))⟩

end SingleControl.AppendixWall
