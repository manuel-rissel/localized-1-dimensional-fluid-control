module
public import SingleControl.Theorems.JointPacketPassive

/-! # Simultaneous smooth lifts and the actual graph on each pulse -/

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

open Planar.WallData (read read_ae)

private theorem weighted_read {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (dom : Domain (interior Ω) Γ) {w : Plane → Y} (hw : Continuous w)
    (d : ι → ℝ) (z : ι → Plane → Y) (hc : ∀ i, Continuous (z i))
    (he : ∀ x, w x = ∑ i, d i • z i x) :
    read dom hw = ∑ i, d i • read dom (hc i) := by
  have ha : ∀ᵐ x ∂volume.restrict (interior Ω), ∀ i,
      (d i • read dom (hc i)) x = d i • z i x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (d i) (read dom (hc i)),read_ae dom (hc i)] with x hx h
    rw [hx,Pi.smul_apply,h]
  apply Lp.ext
  filter_upwards [ha,read_ae dom hw,Lp.coeFn_finsetSum Finset.univ
    (fun i => d i • read dom (hc i))] with x h hx hz
  simp only [hx,hz,Finset.sum_apply,h,he]

namespace JointSources

def extension (d : ι → ℝ) (x : Plane) : ℝ := ∑ i, d i • (S.source i).setup.ζ x

theorem smooth_extension (d : ι → ℝ) : ContDiff ℝ ∞ (S.extension d) :=
  ContDiff.sum fun i _ => (contDiff_const (c := d i)).smul (S.source i).setup.smooth

theorem extension_off (d : ι → ℝ) : OnWall c (S.extension d) := by
  intro x hx h
  exact Finset.sum_eq_zero fun i _ => by rw [(S.source i).setup.vanishes x hx h,smul_zero]

theorem extension_wall (d : ι → ℝ) : ⇑(S.wall d) =ᵐ[Cone.Inlet.ds c] S.extension d ∘ c.ξ := by
  have ha : ∀ᵐ y ∂Cone.Inlet.ds c, ∀ i,
      (d i • (S.source i).setup.q) y = d i • (S.source i).setup.ζ (c.ξ y) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(S.source i).setup.datum,Lp.coeFn_smul (d i) (S.source i).setup.q]
      with y hy he
    rw [he,Pi.smul_apply,hy,Function.comp_apply]
  unfold wall
  filter_upwards [ha,Lp.coeFn_finsetSum Finset.univ (fun i => d i • (S.source i).setup.q)]
    with y h hy
  simp only [hy,Finset.sum_apply,h,Function.comp_apply,extension]

theorem extension_value (d : ι → ℝ) :
    read dom (S.smooth_extension d).continuous = ∑ i, d i • (S.source i).setup.value dom :=
  weighted_read dom _ d (fun i => (S.source i).setup.ζ)
    (fun i => (S.source i).setup.smooth.continuous) fun _ => rfl

theorem extension_diff (d : ι → ℝ) :
    read dom (smooth_gradient (S.smooth_extension d)).continuous =
      ∑ i, d i • (S.source i).setup.diff dom := by
  refine weighted_read dom _ d (fun i => Spatial.gradient (S.source i).setup.ζ)
    (fun i => (smooth_gradient (S.source i).setup.smooth).continuous) ?_
  intro x
  have hd (i : ι) := (S.source i).setup.smooth.differentiable (by simp) x
  change gradMap (fderiv ℝ (S.extension d) x) =
    ∑ i, d i • gradMap (fderiv ℝ (S.source i).setup.ζ x)
  unfold extension
  rw [fderiv_fun_sum (A := fun i y => d i • (S.source i).setup.ζ y)
    (fun i _ => (hd i).const_smul (d i)),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrArg gradMap (fderiv_const_smul (hd i) (d i))).trans (map_smul gradMap _ _)

theorem extension_graph (hr : s.r = T^6*h) (d : ι → ℝ) :
    ∀ᵐ v ∂volume.restrict (Flux.times s.stop s.r),
      DirichletGraph
        (S.state s d v - wallPulse b s 1 v • read dom (S.smooth_extension d).continuous)
        (S.gradient s d v - wallPulse b s 1 v •
          read dom (smooth_gradient (S.smooth_extension d)).continuous) := by
  filter_upwards [S.graph hr d] with v hv
  rw [extension_value,extension_diff,Finset.smul_sum,Finset.smul_sum]
  simp only [wallPulse,Pi.smul_apply,one_smul,smul_assoc,smul_comm (gamma b s.stop s.r v)] at hv ⊢
  exact hv

end JointSources
end SingleControl.SignedRealization
