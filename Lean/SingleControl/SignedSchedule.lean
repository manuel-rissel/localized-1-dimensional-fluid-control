module
public import SingleControl.SignedOrder
public import SingleControl.CollarCutBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The probe order and backward displacement at each physical branch -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}


variable {m : Cut.OutwardLift p Y} {I : Set ℝ} {ℓ ℓ' : ℝ}
  {A A' : List (Action (a₀.standard B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}


variable {F : Finset (Probe I)} {i : Inlet.Fibre p t} {v₀ H : ℝ}

def observed (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (k : Probe I) :=
  B.probe i (components c (fun x => vector ((motion dom p k).Z x)))

theorem observed_neg (dom : Domain Ω Γ) (B : Inlet.Band p t)
    (F : Finset (Probe I)) (k : ↥F) (i : Inlet.Fibre p t) (hv : v₀ ∈ Ioo B.low B.high) :
    observed dom B i k.val v₀ = -CollarWave.inputs dom B F k i v₀ := by
  have hx := Inlet.positive_preimage p (B.positive.trans hv.1) (B.right v₀ hv i)
  ext <;> simp [observed,CollarWave.inputs,Inlet.Band.probe,motion_components dom p k.val hx]

/-- The inverse probe list has positive times. Its signs are in the
backward fields themselves. H is the common physical time factor. -/
def schedule (F : Finset (Probe I)) (b : ↥F → ℝ) (H : ℝ) : List (Probe I × ℝ) :=
  (Finset.univ : Finset ↥F).toList.reverse.map (fun k => (k.val,H * b k))

theorem schedule_eligible (hp : ∀ k ∈ F, Probe.permitted p (traces dom p Y) k)
    {b : ↥F → ℝ} (hb : ∀ k, 0 < b k) (hH : 0 ≤ H) :
    eligible dom p Y (schedule F b H) := by
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨mul_nonneg hH (hb k).le,hp _ k.property⟩

theorem schedule_order (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (hv : v₀ ∈ Ioo B.low B.high) (F : Finset (Probe I)) (b : ↥F → ℝ) (H : ℝ) :
    (schedule F b H).map (fun z => z.2 • observed dom B i z.1 v₀) =
      (PacketCut.undo (PacketCut.Probe (CollarWave.inputs dom B F) b i v₀)).map (H • ·) := by
  simp only [schedule,List.map_map,PacketCut.undo,PacketCut.Probe,← List.map_reverse]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply,observed_neg dom B F k i hv,mul_smul,smul_neg]

end SingleControl.Signed
