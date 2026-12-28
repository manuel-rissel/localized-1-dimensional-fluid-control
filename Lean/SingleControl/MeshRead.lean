module
public import SingleControl.JointWallPhysicalLast

/-! # The effective evolution with finitely many instantaneous scalar updates -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

/-- The body force and wall data use the same global clock. -/
def ReadsPart (dom : Domain Ω Γ) (Y : H Ω) (a b : ℝ)
    (x : Solenoidal Ω) (f : Drive Ω T) (α : ℝ → ℝ) (g : Signals c T) (z : Scalar Ω) : Prop :=
  ∃ (u : Drive Ω (b-a)) (v : Signals c (b-a)),
    (⇑u =ᵐ[time (b-a)] fun t => f (a+t)) ∧
    (⇑v =ᵐ[time (b-a)] fun t => g (a+t)) ∧
    Reads dom Y x u (fun t => α (a+t)) v z

def ReadList (dom : Domain Ω Γ) (Y : H Ω) (f : Drive Ω T) (α : ℝ → ℝ)
    (g : Signals c T) (Q : Scalar Ω →L[ℝ] Scalar Ω) :
    ℝ → Solenoidal Ω → List ℝ → Scalar Ω → Prop
  | a, x, [], z => ReadsPart dom Y a T x f α g z
  | a, x, b :: ts, z => ∃ q, ReadsPart dom Y a b x f α g q ∧
      ReadList dom Y f α g Q b (recover dom (Q q)) ts z

def ReadsKicked (dom : Domain Ω Γ) (Y : H Ω) (x : Solenoidal Ω)
    (f : Drive Ω T) (α : ℝ → ℝ) (g : Signals c T) (τ : Fin n → ℝ)
    (Q : Scalar Ω →L[ℝ] Scalar Ω) (z : Scalar Ω) : Prop :=
  ReadList dom Y f α g Q 0 x (List.ofFn τ) z

end SingleControl.Mesh
