module
public import FlowAnalysis.MathlibImports

/-! # Short pulses uniform over the whole parameter set

R indexes the viscosity and the prescribed force on the fixed horizon.
It carries no topology or compactness hypothesis. The command can depend
only on the real amplitude. Its response can also depend on the physical
parameters and the incoming energy velocity.
-/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set Filter Metric
open scoped Topology
variable {X R : Type} [NormedAddCommGroup X]
  {T a b c M ε : ℝ} {K : Set X} {z : X}

abbrev Sheet (X R : Type) := ℝ → R → X → X

def Window (T a b : ℝ) : Prop := 0 ≤ a ∧ a < b ∧ b ≤ T

def Near (K : Set X) (M ε : ℝ) (f g : Sheet X R) : Prop :=
  ∀ α : ℝ, |α| ≤ M → ∀ q : R, ∀ x ∈ K, dist (f α q x) (g α q x) < ε

/-- The response families include only actual smooth controls. Merging
uses consecutive physical intervals and the very same uncertain data. -/
structure Clock (X R : Type) [NormedAddCommGroup X] (T : ℝ) where
  idle : ℝ → ℝ → R → X → X
  reach : ℝ → ℝ → Set (Sheet X R)
  free : ∀ {a b}, Window T a b → (fun _ => idle a b) ∈ reach a b
  merge : ∀ {a b c}, Window T a b → Window T b c → ∀ {f g : Sheet X R},
    f ∈ reach a b → g ∈ reach b c → (fun α q x => g α q (f α q x)) ∈ reach a c
  reparam : ∀ {a b}, Window T a b → ∀ {f : Sheet X R}, f ∈ reach a b →
    ∀ A : C(ℝ,ℝ), (fun α => f (A α)) ∈ reach a b
  short : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∀ q : R, ∀ x ∈ K, dist (idle a b q x) x < ε
  earlier : ∀ {a b}, Window T a b → ∀ {f : Sheet X R}, f ∈ reach a b →
    ∀ K : Set X, IsCompact K → ∀ M : ℝ, 0 < M →
    ∃ L : Set X, IsCompact L ∧ ∀ δ : ℝ, 0 < δ →
      ∃ s ∈ Ioo a b, b-s < δ ∧ ∃ g ∈ reach a s,
        ∀ α : ℝ, |α| ≤ M → ∀ q : R, ∀ x ∈ K,
          g α q x ∈ L ∧ f α q x = idle s b q (g α q x)
  uniform : ∀ {a b}, Window T a b → ∀ M ε : ℝ, 0 < M → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : R, ∀ x y : X, ‖x‖ ≤ M → dist x y < δ →
      dist (idle a b q x) (idle a b q y) < ε

variable [NormedSpace ℝ X]

/-- The command is chosen before the uncertain data and initial velocity. -/
def Available (P : Clock X R T) (z : X) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ M ε : ℝ, 0 < M → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∃ f ∈ P.reach a b, Near K M ε f (fun α _ x => x + α • z)

/-- Uniform closure for runs of a fixed positive duration. -/
def Covered (P : Clock X R T) (a b : ℝ) (K : Set X) (M : ℝ) (g : Sheet X R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f ∈ P.reach a b, Near K M ε f g

def Direction (P : Clock X R T) (z : X) : Prop :=
  ∀ {a b}, Window T a b → ∀ K : Set X, IsCompact K → ∀ M : ℝ, 0 < M →
    ∀ {g : Sheet X R}, g ∈ P.reach a b → ∀ A : C(ℝ,ℝ),
      Covered P a b K M (fun α q x => g α q x + A α • z)

end SingleControl.UniformReturn
