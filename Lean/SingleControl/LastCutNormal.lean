module
public import SingleControl.LastCutLift
public import SingleControl.PulseLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed generator points out of the inlet -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


abbrev outwardField [GatePair] (w : HarmonicLifts d) := -(Pulse.firstFlow w).Z

theorem outward_normal (p : Densities c) (hd : c.Aligned d)
    (w : @HarmonicLifts p.gates _ _ d) (s : ℝ) (hs : s ∈ Ioo 0 c.L) :
    ⟪vector (@outwardField _ _ p.gates w (c.ξ s)),c.n s⟫_ℝ = p.u s := by
  let pa : GatePair := p.gates
  let y := 1+s/c.L
  have he : c.inletPos y = s := by
    simp only [Arcs.inletPos,y,add_sub_cancel_left]
    field_simp [c.pos.ne']
  have hy := c.inlet_iff.mp (he.symm ▸ hs)
  have hy' : y ∈ Ioo (0:ℝ) 5 := label_open (label_subset (Or.inl hy))
  have ho : @GatePair.g p.gates y = 0 :=
    @GatePair.g_off p.gates y (fun h => by linarith [h.1,hy.2])
  let V := Extension.field w.first.ψ
  have hf : Transit.dot (d.n y 0,d.n y 1) (V (d.ξ y)) =
      (@GatePair.g p.gates y - c.L * p.u (c.inletPos y)) / d.rate y :=
    w.first_trace.flux y hy'
  have hr (i : Fin 2) : d.rate y * d.n y i = c.L * c.n (c.inletPos y) i :=
    congrArg (fun v : Vec => v i) (inlet_normal hd hy)
  have hq (x : Plane) : d.rate y * Transit.dot (d.n y 0,d.n y 1) x =
      c.L * Transit.dot (c.n (c.inletPos y) 0,c.n (c.inletPos y) 1) x := by
    change d.rate y * (d.n y 0 * x.1 + d.n y 1 * x.2) =
      c.L * (c.n (c.inletPos y) 0 * x.1 + c.n (c.inletPos y) 1 * x.2)
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc _ _ x.2,hr,hr,mul_assoc,mul_assoc]
  specialize hq (V (d.ξ y))
  rw [hf,mul_div_cancel₀ _ (d.rate_pos y).ne',ho,hd.inlet _ (Ioo_subset_Icc_self hy),he] at hq
  have hn : Transit.dot (c.n s 0,c.n s 1) (V (c.ξ s)) = -p.u s := by
    apply mul_left_cancel₀ c.pos.ne'
    rw [← hq,zero_sub,mul_neg]
  have hw : c.ξ s ∈ closure Ω := by
    rw [← he,← hd.inlet _ (Ioo_subset_Icc_self hy)]
    exact frontier_subset_closure (d.wall (d.image hy'))
  rw [outwardField,Pi.neg_apply,(Pulse.firstFlow w).agree _ hw]
  simpa [PiLp.inner_apply,Fin.sum_univ_two,vector,Transit.dot,V,add_comm] using congrArg Neg.neg hn

end SingleControl.Cut
