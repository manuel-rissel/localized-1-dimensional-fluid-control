module
public import SingleControl.SignedSolid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Wall persistence for a surviving cut path -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


theorem solid_until (dom : Domain Ω Γ) {s : Switched.Stream}
    (g : Extension.Flow (closure Ω) s.ψ) {V : Set Plane}
    (ho : IsOpen V) {a : ℝ} (hw : ∀ z ∈ frontier Ω, z ∈ V → s.ψ z = a)
    (hx : x ∈ frontier Ω) (hT : 0 ≤ T)
    (hv : ∀ r ∈ Icc (0:ℝ) T, g.Φ (-r) x ∈ V) :
    g.Φ (-T) x ∈ frontier Ω := by
  let s' : Switched.Stream := ⟨fun z => s.ψ z - a,s.smooth.sub contDiff_const⟩
  let g' : Extension.Flow (closure Ω) s'.ψ := {g with
    agree := fun z hz => by
      rw [g.agree z hz]
      simp only [s',Extension.field,fderiv_sub_const] }
  by_contra hn
  have hreg : interior (closure Ω) = Ω :=
    Set.Subset.antisymm (SingleControl.Chart.regular_open dom)
      (dom.isOpen.subset_interior_iff.mpr subset_closure)
  have ht : ∀ r ∈ Icc (0:ℝ) 1, g'.Φ (T*r) (g.Φ (-T) x) ∈ V := by
    intro r hr
    change g.Φ (T*r) (g.Φ (-T) x) ∈ V
    rw [← g.group,show T*r+-T = -(T-T*r) by ring]
    exact hv _ ⟨by nlinarith [hr.2],by nlinarith [hr.1]⟩
  have h := (wall_barrier _ ho).leg dom hreg g'
    (fun z hz h => sub_eq_zero.mpr (hw z hz h)) hn ht 1 (right_mem_Icc.mpr zero_le_one)
  change g.Φ (T*1) (g.Φ (-T) x) ∉ frontier Ω at h
  rw [← g.group,mul_one,add_neg_cancel,g.identity] at h
  exact h hx

variable {j : LocalizedBoundary.Spatial.Chart Ω (frontier Ω)}

theorem cut_remainder (hd : c.Aligned j) (w : @HarmonicLifts p.gates _ _ j)
    (ht : 0 < T) (hr : r ∈ Icc (0:ℝ) (T/2)) :
    letI : GatePair := p.gates
    x ∈ Cut.initial (Cut.outward w) (closure Ω) T →
      (Pulse.firstFlow w).Φ (-r) x ∉ inlet c := by
  let pa : GatePair := p.gates
  intro hx
  apply Cut.inlet_clear hd w (T/2) (half_pos ht)
  intro u hu
  change (Pulse.firstFlow w).Φ (-u) ((Pulse.firstFlow w).Φ (-r) x) ∈ closure Ω
  rw [← (Pulse.firstFlow w).group,← neg_add]
  exact hx (u+r) ⟨add_nonneg hu.1 hr.1,by linarith [hu.2,hr.2]⟩

end SingleControl.Signed
