module

public import SingleControl.CollarInlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Selected regular subbands with the actual finite branch weights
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

theorem finite_branches (B : Inlet.Band p t) : Nonempty (Fintype (Inlet.Fibre p t)) :=
  ⟨(Inlet.finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype⟩

theorem smooth_weight (B : Inlet.Band p t) (hs : U ⊆ Ioo B.low B.high)
    (i : Inlet.Fibre p t) : ContDiffOn ℝ ∞ (B.W i) U := by
  have ha := (B.smooth i).mono hs
  have hd := (smooth_deriv p.smooth_u).comp_contDiffOn ha
  have h := hd.abs (fun _ hu => B.slope_ne i (hs hu))
  exact ((p.smooth_u.comp_contDiffOn ha).mul hd).mul h

/-- A subband with separation tests and all physical coordinates
chosen simultaneously for the same domain and the same inlet. -/
structure Selected (dom : Domain Ω Γ) (p : Densities c) where
  L : ℝ
  f : Frame L
  E : Set Plane
  δ : ℝ
  R : ℝ
  band : Band f Ω E δ R
  θ : ℝ
  aligned : Aligned f c θ
  t : ℝ
  B : Inlet.Band p t
  populated : Nontrivial (Inlet.Fibre p t)
  left : ℝ
  right : ℝ
  lt : left < right
  sub : Ioo left right ⊆ Ioo B.low B.high
  probes : Finset (Separate.Probe (Ioo B.low B.high))
  persist : ∀ i j, EqOn (B.W i) (B.W j) (Ioo left right) ∨
    ∀ s ∈ Ioo left right, B.W i s ≠ B.W j s
  separate : ∀ i j, ∀ s ∈ Ioo left right,
    B.Tied i j (Separate.Y dom p) (Separate.V dom p) probes s → i = j

theorem selected (dom : Domain Ω Γ) (p : Densities c) : Nonempty (Selected dom p) := by
  obtain ⟨L,f,E,δ,R,b⟩ := band_exists dom
  obtain ⟨θ,a⟩ := b.align dom c
  obtain ⟨t,B,hn,l,r,hlr,hs,_,_,V,hV⟩ := Separate.separating_band dom p
  exact ⟨L,f,E,δ,R,b,θ,a,t,B,hn,l,r,hlr,hs,V,fun i j => (hV i j).1,fun i j => (hV i j).2⟩

namespace Selected
variable {dom : Domain Ω Γ} (q : Selected dom p)

def levels := Ioo q.left q.right

def wall : Wall q.L q.levels := q.aligned.standard q.B isOpen_Ioo q.sub

def label (i : Inlet.Fibre p q.t) (u : ℝ) := Aligned.branch q.θ q.B i u

theorem matches_label (i : Inlet.Fibre p q.t) (hu : u ∈ q.levels) :
    q.wall.q (q.label i u) = u ∧ q.wall.weight (q.label i u) = q.B.W i u ∧
    q.f.point (q.label i u) = c.ξ (q.B.a i u) :=
  ⟨q.aligned.speed q.B isOpen_Ioo q.sub i hu,q.aligned.weight q.B isOpen_Ioo q.sub i hu,
    q.aligned.point _ (Ioo_subset_Icc_self (Aligned.interior q.B i (q.sub hu)))⟩

theorem cover (h : q.wall.q s ∈ q.levels) :
    ∃ i : Inlet.Fibre p q.t, q.wall.weight s = q.B.W i (q.wall.q s) ∧
      ∀ d, q.f.chart s d = q.f.chart (q.label i (q.wall.q s)) d := by
  obtain ⟨i,_,_,hw,he⟩ := q.aligned.cover q.B isOpen_Ioo q.sub h
  exact ⟨i,hw,he⟩

theorem branch_point (i : Inlet.Fibre p q.t) (hu : u ∈ q.levels) :
    q.f.n (q.label i u) = (c.n (q.B.a i u) 0,c.n (q.B.a i u) 1) := by
  rw [← q.aligned.normal _ (Ioo_subset_Icc_self (Aligned.interior q.B i (q.sub hu)))]
  simp [label,Aligned.branch,vector]

end Selected
end SingleControl.CollarWave
