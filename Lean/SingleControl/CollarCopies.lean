module

public import SingleControl.CollarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The translated copies in centred arclength coordinates
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

theorem Window.primary (q : Window B U u) (e : Persistent dom B F U)
    (j : Inlet.Fibre p t) : (q.data e j).C j :=
  (q.class_iff e j j).mpr ⟨rfl,rfl,fun _ _ => rfl⟩

theorem copy_shift (q : Window B U u) (e : Persistent dom B F U) (θ : ℝ)
    (hi : (q.data e j).C i) (hv : v ∈ q.levels) :
    Aligned.branch θ B i v = Aligned.branch θ B j v +
      (Aligned.branch θ B i u - Aligned.branch θ B j u) := by
  have he := (Signed.stable_window e q j).offset ((Signed.class_eq e q).mp hi) hv
  unfold Aligned.branch
  rw [he]
  ring

theorem copy_slope (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hi : (q.data e j).C i) (hv : v ∈ q.levels) :
    deriv (fullTrace f θ p.u) (Aligned.branch θ B i v) =
      deriv (fullTrace f θ p.u) (Aligned.branch θ B j v) := by
  have hn := e.inside (q.sub hv)
  have he := (e.tied i j u (q.sub q.mem) v (q.sub hv)).mp ((q.class_iff e j i).mp hi)
  rw [branch_slope a hn,branch_slope a hn]
  exact (B.equal_slopes i j hn he.1 he.2.1).1

def testTrace (f : Frame L) (θ : ℝ) (dom : Domain Ω Γ) (B : Inlet.Band p t)
    (F : Finset (Separate.Probe I)) (j : Inlet.Fibre p t) (u : ℝ)
    (ψ : ℝ → ℝ) := fullTrace f θ (Signed.copies dom B F j u ψ)

theorem copy_values (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (i : Inlet.Fibre p t) (hv : v ∈ q.levels) :
    ((q.data e j).C i →
      testTrace f θ dom B F j u ψ (Aligned.branch θ B i v) = ψ (B.a j v)) ∧
    (¬ (q.data e j).C i →
      testTrace f θ dom B F j u ψ (Aligned.branch θ B i v) = 0) := by
  have he := (Signed.stable_window e q j).values hp i hv
  have hi := (Signed.class_eq (i := j) (j := i) e q).trans (Signed.mem_tied.trans
    (e.tied j i u (q.sub q.mem) v (q.sub hv)))
  rw [testTrace,Aligned.branch,a.exact_trace (Aligned.interior B i (e.inside (q.sub hv)))]
  exact ⟨he.1 ∘ hi.mp,he.2 ∘ mt hi.mpr⟩

theorem copy_support (q : Window B U u) (e : Persistent dom B F U)
    (f : Frame L) (θ : ℝ) (hk : K ⊆ q.levels) (hp : tsupport ψ ⊆ B.a j '' K)
    (hs : testTrace f θ dom B F j u ψ s ≠ 0) :
    fullTrace f θ p.u s ∈ K := by
  by_contra hn
  apply hs
  unfold testTrace fullTrace Signed.copies
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hz
  obtain ⟨v,hv,he⟩ := hp (subset_tsupport _ hz)
  rw [(Signed.stable_window e q j).offset hi (hk hv)] at he
  have hh := add_right_cancel he
  have h := B.right _ (e.inside (q.sub (hk hv))) i
  rw [hh] at h
  exact hn (show p.u (label f θ s) ∈ K by rwa [label,h])

theorem copy_smooth (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hs : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (testTrace f θ dom B F j u ψ) :=
  a.smooth _ ((Signed.stable_window e q j).trace hs hp)

end SingleControl.CollarWave
