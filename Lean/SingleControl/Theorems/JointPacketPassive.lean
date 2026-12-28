module
public import SingleControl.Theorems.JointPacketFlux

/-! # Exact joint passive solution, wall signal and transported sample -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}
open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U]
  (S : JointSources tube v₀ q e j K₀ K prep Ψ χ τ T h M gain r R B₂ J O)
  {s : Pulse.Slot} {v : ℝ}

namespace JointSources

def state (s : Pulse.Slot) (d : ι → ℝ) (t : ℝ) : Scalar (interior Ω) :=
  ∑ i, (S.source i).state s (d i) t

def gradient (s : Pulse.Slot) (d : ι → ℝ) (t : ℝ) : H (interior Ω) :=
  ∑ i, (S.source i).grad s (d i) t

def wall (d : ι → ℝ) : Cone.Rough.BoundaryData c := ∑ i, d i • (S.source i).setup.q

theorem wall_ae (d : ι → ℝ) :
    ⇑(S.wall d) =ᵐ[Cone.Inlet.ds c] fun y => I.φ y * S.combined d (p.u y) := by
  have he : ∀ᵐ y ∂Cone.Inlet.ds c, ∀ i, (d i • (S.source i).setup.q) y =
      d i * (I.φ y * (S.source i).χ (p.u y)) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(S.source i).setup.trace,Lp.coeFn_smul (d i) (S.source i).setup.q]
      with y hy he
    rw [he,Pi.smul_apply,smul_eq_mul,hy]
  unfold wall
  filter_upwards [he,Lp.coeFn_finsetSum Finset.univ (fun i => d i • (S.source i).setup.q)]
    with y hy he
  rw [he,Finset.sum_apply,combined,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hy i).trans (mul_left_comm _ _ _)

theorem trace (hr : s.r = T^6*h) (d : ι → ℝ) (ht : v ∈ Flux.times s.stop s.r) :
    TracePair (S.state s d v) (S.gradient s d v)
      (wallPulse b s 1 v • Cone.Passive.pairing dom (S.wall d)) := by
  intro w
  simp only [state,gradient,wall,map_sum,inner_sum,← Finset.sum_add_distrib,
    Pi.smul_apply,Cone.Passive.pairing,sum_inner,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(S.source i).trace hr (d i) ht w]
  simp only [Pi.smul_apply,smul_eq_mul,Cone.Passive.pairing,wallPulse,real_inner_smul_left]
  ring

theorem passive (hr : s.r = T^6*h) (d : ι → ℝ) :
    PassiveFlux s (S.state s d)
      (Calibration.signedDrift (driftPulse b s) v₀.Y₀ (S.state s d) - S.gradient s d) := by
  obtain ⟨C,hc,hv⟩ := JointWall.harmonic_bound dom v₀.lift
  exact passive_signed_sum hc hv (fun i => (S.source i).passive hr (d i))

theorem graph (hr : s.r = T^6*h) (d : ι → ℝ) :
    ∀ᵐ v ∂volume.restrict (Flux.times s.stop s.r),
      DirichletGraph
        (S.state s d v - ∑ i, wallPulse b s (d i) v • (S.source i).setup.value dom)
        (S.gradient s d v - ∑ i, wallPulse b s (d i) v • (S.source i).setup.diff dom) := by
  filter_upwards [ae_all_iff.mpr (fun i => (S.source i).graph hr (d i))] with v hv
  rw [state,gradient,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact dirichlet_graph_sum hv

theorem square (hr : s.r = T^6*h) (d : ι → ℝ) :
    MemLp (S.gradient s d) 2 (volume.restrict (Flux.times s.stop s.r)) :=
  memLp_finsetSum _ (fun i _ => (S.source i).square hr (d i))

/-- The same fixed transport acts on all components, for any amplitudes. -/
theorem sample (Q : Scalar (interior Ω) →L[ℝ] Scalar (interior Ω))
    (s : Pulse.Slot) (d : ι → ℝ) :
    Q (S.state s d s.stop) = ∑ i, d i • Q (S.source i).unit := by
  rw [state,map_sum]
  exact Finset.sum_congr rfl fun i _ => (S.source i).sampled Q s (d i)

end JointSources
end SingleControl.SignedRealization
