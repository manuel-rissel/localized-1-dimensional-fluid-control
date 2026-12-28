module
public import SingleControl.SignedTrimmed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compact collars covering the supports of all packet legs -/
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


def Covers {U : Set ℝ} (W : List (Leg U)) (H : Set ℝ) : Prop :=
  ∀ l ∈ W, tsupport l.a.toFun ⊆ interior H

def Incident (B : Inlet.Band p t) (H : Set ℝ) (ρ : ℝ) (x : Plane) : Prop :=
  ∃ i v d, v ∈ H ∧ d ∈ Ioc 0 ρ ∧ x = site B i v d

theorem enlarge {U : Set ℝ} (ho : IsOpen U) (hc : IsCompact K) (hk : K ⊆ U)
    (W : List (Leg U)) : ∃ H, IsCompact H ∧ K ⊆ H ∧ H ⊆ U ∧ Covers W H := by
  induction W generalizing K with
  | nil => exact ⟨K,hc,Subset.rfl,hk,fun _ hl => False.elim (List.not_mem_nil hl)⟩
  | cons l W ih =>
    obtain ⟨D,hd,hi,hu⟩ := exists_compact_between l.a.compact ho l.a.inside
    obtain ⟨H,hH,hkh,hh,hW⟩ := ih (hc.union hd) (union_subset hk hu)
    refine ⟨H,hH,subset_union_left.trans hkh,hh,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hi.trans (interior_mono (subset_union_right.trans hkh))
    exact hW _ hk

theorem incident_of_patch (a : Aligned f c θ) (b : CollarWave.Band f Ω E δ R)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : H₀ ⊆ Ioo B.low B.high)
    {i : Inlet.Fibre p t} (hx : x ∈ closure Ω) (hn : x ∉ inlet c)
    (hp : x ∈ CollarWave.patch B i (interior H₀) (min R ρ / 4)) :
    Incident B H₀ ρ x := by
  obtain ⟨v,hv,d,hd,rfl⟩ := hp
  have hr : |d| ≤ R := by linarith [min_le_left R ρ,b.positive]
  have hu := hs (interior_subset hv)
  have hΩ : site B i v d ∈ Ω := by
    by_contra hm
    have hw : site B i v d ∈ frontier Ω := ⟨hx,fun hz => hm (interior_subset hz)⟩
    rw [b.wall] at hw
    obtain ⟨s,he⟩ := hw
    have he' : f.chart s 0 = f.chart (Aligned.branch θ B i v) d := by
      rw [a.site B i hu]
      simpa only [Frame.chart,zero_smul,sub_zero] using he
    have h₀ := (b.same_depth (by simpa using b.positive.le) hr he').2
    rw [← h₀] at hn
    apply hn
    exact ⟨B.a i v,Ioo_subset_Icc_self (Aligned.interior B i hu),by simp [site,inletPoint]⟩
  rw [← a.site B i hu] at hΩ
  exact ⟨i,v,d,interior_subset hv,⟨(b.side _ _ hr).mp hΩ,by
    linarith [min_le_right R ρ,le_abs_self d]⟩,rfl⟩

theorem separated_patch (a : Aligned f c θ) (b : CollarWave.Band f Ω E δ R)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : H₀ ⊆ Ioo B.low B.high)
    (hc : IsCompact K) (hk : K ⊆ interior H₀) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      ∀ i, ∀ v ∈ K, 2*r ≤ dist x (c.ξ (B.a i v)) := by
  let :=  Classical.choice (finite_branches B)
  let Z := ⋃ i : Inlet.Fibre p t, (c.ξ ∘ B.a i) '' K
  have hc' : IsCompact Z := isCompact_iUnion (fun i =>
    hc.image_of_continuousOn (c.smooth.continuous.comp_continuousOn
      ((B.smooth i).continuousOn.mono (hk.trans (interior_subset.trans hs)))))
  let D := ⋃ i, CollarWave.patch B i (interior H₀) (min R ρ / 4)
  have ho : IsOpen D := isOpen_iUnion (fun i => patch_open a
    (b.shrink (lt_min b.positive hρ) (min_le_left _ _)) isOpen_interior (interior_subset.trans hs) i)
  have he : Z ⊆ D := by
    intro x hx
    obtain ⟨i,v,hv,rfl⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i,v,hk hv,0,?_,by simp [site,inletPoint]⟩
    rw [abs_zero]
    exact div_pos (lt_min b.positive hρ) (by norm_num)
  obtain ⟨ε,hε,ht⟩ := hc'.exists_thickening_subset_open ho he
  refine ⟨min (ε/2) 1,⟨lt_min (by positivity) zero_lt_one,min_le_right _ _⟩,?_⟩
  intro x hx hn hi i v hv
  apply le_of_not_gt
  intro hd
  have hh : dist x (c.ξ (B.a i v)) < ε := by linarith [min_le_left (ε/2) 1]
  obtain ⟨j,hj⟩ := mem_iUnion.mp
    (ht (mem_thickening_iff.mpr ⟨_,mem_iUnion.mpr ⟨i,v,hv,rfl⟩,hh⟩))
  exact hi (incident_of_patch a b hρ hs hx hn hj)

end SingleControl.Signed
