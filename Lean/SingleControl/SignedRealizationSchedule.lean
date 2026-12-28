module
public import SingleControl.SignedRealizationCopies

/-! # Weighted cut schedules for physical probes -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.Signed (Approximable Played Links through continuous_moves zero_field inlet_closed
  disjoint move_sub scalar Positive positive_source positive_weighted field_neg extend_clear)
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ} {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

variable {I : Law p}


open SingleControl.Inlet
open SingleControl.Separate (components)
variable {B : Band p t} {i j : Fibre p t} {F : Finset (Probe I)}
  {P : List (Probe I × ℝ)} {a₀ b₀ y v₀ H : ℝ} {U : Set ℝ}

def observed (dom : Domain Ω Γ) (B : Inlet.Band p t) {I : Law p} (i : Inlet.Fibre p t)
    (k : Probe I) :=
  B.probe i (components c (fun x => vector ((motion dom p k).Z x)))

theorem observed_neg (dom : Domain Ω Γ) (B : Inlet.Band p t) {I : Law p}
    (F : Finset (Probe I)) (k : ↥F) (i : Inlet.Fibre p t) (hv : v₀ ∈ Ioo B.low B.high) :
    observed dom B i k.val v₀ = -inputs dom B F k i v₀ := by
  have hx := Inlet.positive_preimage p (B.positive.trans hv.1) (B.right v₀ hv i)
  ext <;> simp [observed,inputs,Inlet.Band.probe,motion_components dom p k.val hx]

/-- The inverse probe list has positive times. Its signs are in the
backward fields themselves. H is the common physical time factor. -/
def schedule (F : Finset (Probe I)) (b : ↥F → ℝ) (H : ℝ) : List (Probe I × ℝ) :=
  (Finset.univ : Finset ↥F).toList.reverse.map (fun k => (k.val,H * b k))

theorem schedule_eligible
    {b : ↥F → ℝ} (hb : ∀ k, 0 < b k) (hH : 0 ≤ H) :
    eligible (schedule F b H) := by
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg hH (hb k).le

theorem schedule_order (dom : Domain Ω Γ) (B : Inlet.Band p t) {I : Law p} (i : Inlet.Fibre p t)
    (hv : v₀ ∈ Ioo B.low B.high) (F : Finset (Probe I)) (b : ↥F → ℝ) (H : ℝ) :
    (schedule F b H).map (fun z => z.2 • observed dom B i z.1 v₀) =
      (PacketCut.undo (PacketCut.Probe (inputs dom B F) b i v₀)).map (H • ·) := by
  simp only [schedule,List.map_map,PacketCut.undo,PacketCut.Probe,← List.map_reverse]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply,observed_neg dom B F k i hv,mul_smul,smul_neg]

theorem class_eq [Live I B i U] (a : Persistent dom B F U) (q : Window B U v₀) :
    (q.data a i).C j ↔ j ∈ tied dom B F i v₀ := by
  rw [q.class_iff a i j,mem_tied]
  exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,fun k hk => (h.2.2 k hk).symm⟩,
    fun h => ⟨h.1.symm,h.2.1.symm,fun k hk => (h.2.2 k hk).symm⟩⟩

theorem schedule_eq (a : Persistent dom B F U) (q : Window B U v₀)
    (i j : Fibre p t) [Live I B i U] {u : ℝ} (hu : u ∈ q.levels) (b : ↥F → ℝ) (H : ℝ) :
    (schedule F b H).map (fun z => z.2 • observed dom B j z.1 u) =
      (PacketCut.undo (PacketCut.Probe (q.data a i).V b j u)).map (H • ·) :=
  schedule_order dom B j (a.inside (q.sub hu)) F b H

theorem schedule_ready [Live I B i U] (a : Persistent dom B F U) (q : Window B U v₀)
    {K : Set ℝ} {α d r N m H : ℝ} {b : ↥F → ℝ}
    (h : (q.data a i).Ready K α b d r N m)
    (hH : 0 ≤ H) :
    eligible (schedule F b H) :=
  schedule_eligible h.bp hH

end SingleControl.SignedRealization
