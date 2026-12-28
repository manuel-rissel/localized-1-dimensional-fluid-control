module
public import SingleControl.SignedRealizationWalk

/-! # Model data on a regular subband with a live branch -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff
open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t} {I : Law p}


variable {dom : Domain Ω Γ} {F : Finset (Probe I)} {j : Inlet.Fibre p t}

def weights (I : Law p) (B : Inlet.Band p t) (i : Inlet.Fibre p t) :=
  B.signedWeight i I.φ

theorem smooth_weight (I : Law p) (B : Inlet.Band p t) (hs : U ⊆ Ioo B.low B.high)
    (i : Inlet.Fibre p t) : ContDiffOn ℝ ∞ (weights I B i) U := by
  have ha := (B.smooth i).mono hs
  have hd := (smooth_deriv p.smooth_u).comp_contDiffOn ha
  have h := hd.abs (fun _ hu => B.slope_ne i (hs hu))
  exact ((I.trace.smooth.comp_contDiffOn ha).mul hd).mul h

theorem weight (I : Law p) (a : Aligned f c θ) (B : Inlet.Band p t)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) (hu : u ∈ U) :
    (I.wall a B ho hs).weight (Aligned.branch θ B i u) = weights I B i u := by
  change fullTrace f θ I.φ (θ+B.a i u) * deriv (fullTrace f θ p.u) (θ+B.a i u) *
    |deriv (fullTrace f θ p.u) (θ+B.a i u)| = _
  rw [a.exact_trace (Aligned.interior B i (hs hu)),a.exact_deriv (Aligned.interior B i (hs hu))]
  rfl

structure Window (B : Inlet.Band p t) (U : Set ℝ) (u : ℝ)
    extends CollarWave.Window B U u

theorem window_exists (B : Inlet.Band p t) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hu : u ∈ U) : Nonempty (Window B U u) := by
  obtain ⟨q⟩ := CollarWave.window_exists B ho hs hu
  exact ⟨⟨q⟩⟩

/-- Only the target branch must have nonzero weight. -/
class Live (I : Law p) (B : Inlet.Band p t) (j : Inlet.Fibre p t) (U : Set ℝ) : Prop where
  nz : ∀ v ∈ U, weights I B j v ≠ 0

/-- These are the persistence assumptions of the packet lemma before
shrinking around the chosen interior height. -/
structure Persistent (dom : Domain Ω Γ) (B : Inlet.Band p t)
    {I : Law p} (F : Finset (Probe I)) (U : Set ℝ) : Prop where
  inside : U ⊆ Ioo B.low B.high
  weight : ∀ i j, EqOn ((weights I B) i) ((weights I B) j) U ∨ ∀ s ∈ U, (weights I B) i s ≠ (weights I B) j s
  tied : ∀ i j, ∀ s ∈ U, ∀ s' ∈ U,
    B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) F s ↔
      B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) F s'

def inputs (dom : Domain Ω Γ) (B : Inlet.Band p t) {I : Law p} (F : Finset (Probe I))
    (k : ↥F) (i : Inlet.Fibre p t) := B.probe i (V dom p k.1)

theorem tied_iff (dom : Domain Ω Γ) (B : Inlet.Band p t) {I : Law p} (F : Finset (Probe I))
    (i j : Inlet.Fibre p t) (s : ℝ) :
    PacketCut.Tied (weights I B) (fun i => B.Xtest i (Separate.Y dom p)) (inputs dom B F) i j s ↔
    B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) F s := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun k hk => h.2.2 ⟨k,hk⟩⟩
  exact fun h => ⟨h.1,h.2.1,fun k => h.2.2 k.val k.property⟩

namespace Window
variable (q : Window B U u) (a : Persistent dom B F U) (j : Inlet.Fibre p t)

def levels := Ioo q.left q.right

theorem sub : q.levels ⊆ U := Ioo_subset_Icc_self.trans q.inside

def data (q : Window B U u) (a : Persistent dom B F U) (j : Inlet.Fibre p t)
    [Live I B j U] : PacketCut.Band (Inlet.Fibre p t) (↥F) where
  U := q.levels
  t₀ := u
  j := j
  m := q.m
  w := weights I B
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
  smooth := smooth_weight I B (q.sub.trans a.inside)
  nz v hv := Live.nz (I := I) (B := B) (j := j) v (q.sub hv)
  conX i := (B.X_continuous i (Separate.Y_continuous dom p).continuousOn).mono
    (q.sub.trans a.inside)
  conV k i := (B.probe_continuous i (V_continuous dom p k.1).continuousOn).mono
    (q.sub.trans a.inside)
  weights i k := (a.weight i k).imp (fun h => h.mono q.sub) (fun h v hv => h v (q.sub hv))
  tuples i k := by
    have h (v : ℝ) (hv : v ∈ q.levels) :=
      (tied_iff dom B F i k v).trans (a.tied i k v (q.sub hv) u (q.sub q.mem))
    by_cases he : B.SignedTied i k I.φ (Separate.Y dom p) (V dom p) F u
    · exact Or.inl fun v hv => (h v hv).mpr he
    exact Or.inr fun v hv => mt (h v hv).mp he

theorem class_iff [Live I B j U] (i : Inlet.Fibre p t) :
    (q.data a j).C i ↔ B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) F u :=
  tied_iff _ _ _ _ _ _

end Window

end SingleControl.SignedRealization
