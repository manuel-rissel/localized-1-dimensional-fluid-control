module

public import SingleControl.CollarSelected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Persistence of the incident branch in a physical neighborhood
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

open Metric

/-- The actual point determined by the original inlet parametrization. -/
def inletPoint (c : Arcs Ω Γ) (s d : ℝ) : Plane :=
  c.ξ s - d • ((c.n s 0,c.n s 1) : Plane)

def site (B : Inlet.Band p t) (i : Inlet.Fibre p t) (u d : ℝ) :=
  inletPoint c (B.a i u) d

def position (B : Inlet.Band p t) (i : Inlet.Fibre p t) (h u d : ℝ) : Plane :=
  (u/h,|deriv p.u (B.a i u)| * d/h)

theorem Aligned.chart (a : Aligned f c θ) {y : ℝ} (hy : y ∈ Ioo 0 c.L) (d : ℝ) :
    f.chart (θ+y) d = inletPoint c y d := by
  have h := Ioo_subset_Icc_self hy
  rw [Frame.chart,inletPoint,a.point _ h,← a.normal _ h]
  simp [vector]

theorem Aligned.site (a : Aligned f c θ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (hu : u ∈ Ioo B.low B.high) (d : ℝ) :
    f.chart (Aligned.branch θ B i u) d = site B i u d :=
  a.chart (Aligned.interior B i hu) d

def patch (B : Inlet.Band p t) (i : Inlet.Fibre p t) (U : Set ℝ) (r : ℝ) :=
  {x | ∃ u ∈ U, ∃ d, |d| < r ∧ site B i u d = x}

theorem patch_open (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) :
    IsOpen (patch B i U (R/4)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,e,he,rfl⟩
  have hd := ((B.smooth i).contDiffAt (isOpen_Ioo.mem_nhds (hs hu))).hasStrictDerivAt (by simp)
  have hn : deriv (B.a i) u ≠ 0 := right_ne_zero_of_mul
    ((B.inverse_slope i (hs hu)).trans_ne one_ne_zero)
  have h₁ : B.a i '' U ∈ 𝓝 (B.a i u) := by
    rw [← hd.map_nhds_eq hn]
    exact Filter.image_mem_map (ho.mem_nhds hu)
  have h₂ : (fun y => θ+y) '' (B.a i '' U) ∈ 𝓝 (θ+B.a i u) := by
    change (Homeomorph.addLeft θ) '' (B.a i '' U) ∈ 𝓝 ((Homeomorph.addLeft θ) (B.a i u))
    rw [← (Homeomorph.addLeft θ).map_nhds_eq (B.a i u)]
    exact Filter.image_mem_map h₁
  have h₃ := b.jac (θ+B.a i u) e (by linarith [b.positive])
  rw [← a.site B i (hs hu),Aligned.branch,← (frame_local_inverse f h₃).1]
  apply eventually_map.mpr
  filter_upwards [prod_mem_nhds h₂ (isOpen_Ioo.mem_nhds (abs_lt.mp he))] with y hy
  obtain ⟨⟨_,⟨v,hv,rfl⟩,he'⟩,hy'⟩ := hy
  exact ⟨v,hv,y.2,abs_lt.mpr hy',(a.site B i (hs hv) y.2).symm.trans
    (congrArg (fun s => f.chart s y.2) he')⟩

theorem patch_margin (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (i : Inlet.Fibre p t) :
    ∃ r > 0, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) < r →
      x ∈ patch B i U (R/4) := by
  let m : Plane → Plane := fun y => f.chart (θ+B.a i y.1) y.2
  have hh : ContinuousOn m (K ×ˢ Icc 0 (R/8)) :=
    f.cmap.comp_continuousOn ((continuousOn_const.add
      (((B.smooth i).continuousOn.mono (hk.trans hs)).comp continuous_fst.continuousOn
        (fun _ h => h.1))).prodMk continuous_snd.continuousOn)
  have hi : m '' (K ×ˢ Icc 0 (R/8)) ⊆ patch B i U (R/4) := by
    rintro _ ⟨⟨u,d⟩,⟨hu,hd⟩,rfl⟩
    exact ⟨u,hk hu,d,by rw [abs_of_nonneg hd.1];linarith [hd.2,b.positive],
      (a.site B i (hs (hk hu)) d).symm⟩
  obtain ⟨r,hr,ht⟩ := ((hc.prod isCompact_Icc).image_of_continuousOn hh).exists_thickening_subset_open
    (patch_open a b ho hs i) hi
  refine ⟨r,hr,?_⟩
  intro u hu d hd x hx
  exact ht (mem_thickening_iff.mpr ⟨site B i u d,
    ⟨(u,d),⟨hu,Ioc_subset_Icc_self hd⟩,a.site B i (hs (hk hu)) d⟩,hx⟩)

end SingleControl.CollarWave
