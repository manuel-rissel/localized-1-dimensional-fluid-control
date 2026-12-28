module

public import SingleControl.CollarWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The cut model on the physical branches and finite probe family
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

variable {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}

/-- These are the persistence assumptions of the packet lemma before
shrinking around the chosen interior height. -/
structure Persistent (dom : Domain Ω Γ) (B : Inlet.Band p t)
    (F : Finset (Separate.Probe I)) (U : Set ℝ) : Prop where
  inside : U ⊆ Ioo B.low B.high
  weight : ∀ i j, EqOn (B.W i) (B.W j) U ∨ ∀ s ∈ U, B.W i s ≠ B.W j s
  tied : ∀ i j, ∀ s ∈ U, ∀ s' ∈ U,
    B.Tied i j (Separate.Y dom p) (Separate.V dom p) F s ↔
      B.Tied i j (Separate.Y dom p) (Separate.V dom p) F s'

theorem Selected.persistent (q : Selected dom p) : Persistent dom q.B q.probes q.levels := by
  refine ⟨q.sub,q.persist,?_⟩
  have he (i j : Inlet.Fibre p q.t) (s : ℝ) (hs : s ∈ q.levels) :
      q.B.Tied i j (Separate.Y dom p) (Separate.V dom p) q.probes s ↔ i = j :=
    ⟨q.separate i j s hs,by rintro rfl;exact ⟨rfl,rfl,fun _ _ => rfl⟩⟩
  exact fun i j s hs s' hs' => (he i j _ hs).trans (he i j _ hs').symm

def inputs (dom : Domain Ω Γ) (B : Inlet.Band p t) (F : Finset (Separate.Probe I))
    (k : ↥F) (i : Inlet.Fibre p t) := B.probe i (Separate.V dom p k.1)

theorem tied_iff (dom : Domain Ω Γ) (B : Inlet.Band p t) (F : Finset (Separate.Probe I))
    (i j : Inlet.Fibre p t) (s : ℝ) :
    PacketCut.Tied B.W (fun i => B.Xtest i (Separate.Y dom p)) (inputs dom B F) i j s ↔
    B.Tied i j (Separate.Y dom p) (Separate.V dom p) F s := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun k hk => h.2.2 ⟨k,hk⟩⟩
  exact fun h => ⟨h.1,h.2.1,fun k => h.2.2 k.val k.property⟩

namespace Window
variable (q : Window B U u) (a : Persistent dom B F U) (j : Inlet.Fibre p t)

def levels := Ioo q.left q.right

theorem sub : q.levels ⊆ U := Ioo_subset_Icc_self.trans q.inside

def data (q : Window B U u) (a : Persistent dom B F U) (j : Inlet.Fibre p t) :
    PacketCut.Band (Inlet.Fibre p t) (↥F) where
  U := q.levels
  t₀ := u
  j := j
  m := q.m
  w := B.W
  X i := B.Xtest i (Separate.Y dom p)
  V := inputs dom B F
  op := isOpen_Ioo
  pos := fun _ hv => B.positive.trans (a.inside (q.sub hv)).1
  mem := q.mem
  flux := q.positive
  out i v hv := by
    change -v * |deriv p.u (B.a i v)| ≤ -q.m
    rw [neg_mul]
    exact neg_le_neg (q.flux _ _ (Ioo_subset_Icc_self hv))
  smooth := smooth_weight B (q.sub.trans a.inside)
  nz _ hv := B.weight_ne j (a.inside (q.sub hv))
  conX i := (B.X_continuous i (Separate.Y_continuous dom p).continuousOn).mono
    (q.sub.trans a.inside)
  conV k i := (B.probe_continuous i (Separate.V_continuous dom p k.1).continuousOn).mono
    (q.sub.trans a.inside)
  weights i k := (a.weight i k).imp (fun h => h.mono q.sub) (fun h v hv => h v (q.sub hv))
  tuples i k := by
    have h (v : ℝ) (hv : v ∈ q.levels) :=
      (tied_iff dom B F i k v).trans (a.tied i k v (q.sub hv) u (q.sub q.mem))
    by_cases he : B.Tied i k (Separate.Y dom p) (Separate.V dom p) F u
    · exact Or.inl fun v hv => (h v hv).mpr he
    exact Or.inr fun v hv => mt (h v hv).mp he

theorem class_iff (i : Inlet.Fibre p t) :
    (q.data a j).C i ↔ B.Tied i j (Separate.Y dom p) (Separate.V dom p) F u :=
  tied_iff _ _ _ _ _ _

end Window

theorem Selected.singleton (q : Selected dom p) (v : Window q.B q.levels u)
    (i j : Inlet.Fibre p q.t) : (v.data q.persistent j).C i ↔ i = j :=
  (v.class_iff q.persistent j i).trans
    ⟨q.separate i j u (v.sub v.mem),by rintro rfl; exact ⟨rfl,rfl,fun _ _ => rfl⟩⟩

end SingleControl.CollarWave
