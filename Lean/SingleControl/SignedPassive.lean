module
public import SingleControl.SignedPassivePath
public import SingleControl.ConeHeatChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The same background velocity for every smooth signed wall profile -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}


/-- Only the wall trace changes. The field, arclength origin and L²
background are definitionally the given ones. -/
def change_trace (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a : Setup f c p φ) (hψ : SingleControl.Inlet.Trace c ψ) : Setup f c p ψ :=
  let ext := Cone.Passive.full_extension_data tube dom a.aligned hψ
  let hz := ext.choose_spec
  let hv := trace_value dom hψ hz.2.2.1 hz.2.2.2
  let hq := (Cone.Inlet.trace_Lp hψ).coeFn_toLp
  ⟨a.θ,a.Y₀,a.Y,a.M,ext.choose,_,a.aligned,a.lift,a.field,a.represents,a.flux,
    hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,hv.1,hq,hq.trans hv.2⟩

theorem SlotPath.graph_ae (q : SlotPath dom a b ρ e) :
    ∀ᵐ t ∂volume.restrict (Flux.times e ρ),
      DirichletGraph (q.Q t - gamma b e ρ t • a.value dom) (q.D t - gamma b e ρ t • a.diff dom) :=
  (ae_restrict_mem measurableSet_Icc).mono q.graph

theorem SlotPath.diffusion (q : SlotPath dom a b ρ e) :
    MemLp q.D 2 (volume.restrict (Flux.times e ρ)) :=
  q.grad.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)

variable {ι : Type} [Fintype ι] {ℓ T B K : ℝ} {u : ι → ℝ} {g : ι → ℝ → ℝ}
  {prep : Calibration.Preparation b}

theorem SlotPath.packet (q : SlotPath dom a b ρ e)
    (tube : Tube f A E δ) (he : fullTrace f a.θ ψ = Calibration.wall g)
    (hg : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total (-a.Y) s d ≤ B)
    (hw : Calibration.Windows L ℓ B (f.flux (-a.Y)) u g)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hd : ∀ s, ∀ t ∈ Icc (0:ℝ) 1, |Calibration.wall g s*b t| ≤ B)
    (hc : Calibration.Decay prep B K) (hK : 0 ≤ K) (hT : T ∈ Ioc (0:ℝ) 1)
    (hf : ℓ < δ) (hl : ℓ ≤ T^2) (hr : ρ = T^6*ℓ) :
    Calibration.Packet f A E δ (-a.Y) prep B K T ℓ ρ e u g q.W :=
  ⟨tube,a.field.smooth.neg,hg,hw,hb,hd,hc,hK,hT,hf,hl,hr,q.classical,he ▸ q.boundary⟩

end SingleControl.Signed
