module
public import SingleControl.SignedGridJetOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Smooth separation of the branches in a compact speed band -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U I : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}


structure GridMask (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (i : Inlet.Fibre p t) (φ : ℝ → ℝ) (M : ℝ) : Prop where
  jet : Jet φ 1 M
  periodic : Function.Periodic φ L
  ident : ∀ s, fullTrace f θ p.u s ∈ K →
    label f θ s = B.a i (fullTrace f θ p.u s) → φ s = fullTrace f θ p.u s
  support : ∀ s, fullTrace f θ p.u s ∈ K →
    s ∈ tsupport φ → label f θ s = B.a i (fullTrace f θ p.u s)

theorem grid_mask (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hc : IsCompact K) (hk : K ⊆ q.levels) (i : Inlet.Fibre p t) :
    ∃ φ M, GridMask f θ B K i φ M := by
  obtain ⟨W,ho,hw,hw',hc'⟩ := exists_open_between_and_isCompact_closure hc
    (show IsOpen q.levels from isOpen_Ioo) hk
  have hq := q.sub.trans e.inside
  have him := hc'.image_of_continuousOn ((B.smooth i).continuousOn.mono (hw'.trans hq))
  obtain ⟨g,hs,_,hg,hu⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (branch_open B hq i) him.isClosed (image_mono hw')
  have htr : Inlet.Trace c g := by
    refine ⟨hs,fun x hx => ?_⟩
    by_contra hn
    obtain ⟨v,hv,rfl⟩ := hg.subset (show x ∈ Function.support g from hn)
    exact hx (Aligned.interior B i (hq hv))
  let φ := fun x => fullTrace f θ g x * fullTrace f θ p.u x
  have hp : Function.Periodic φ L := (fullTrace_periodic f θ g).mul (fullTrace_periodic f θ p.u)
  have hsp := a.smooth _ (Inlet.inlet_trace p)
  have hd := (a.smooth _ htr).mul hsp
  obtain ⟨M,_,hm⟩ := periodic_jet f.length hd hp
  have hid (s : ℝ) (hv : fullTrace f θ p.u s ∈ W)
      (he : label f θ s = B.a i (fullTrace f θ p.u s)) : φ s = fullTrace f θ p.u s := by
    have he' := (hu (label f θ s)).mp ⟨_,subset_closure hv,he.symm⟩
    change g (label f θ s) * _ = _
    rw [he',one_mul]
  have hsupp (s : ℝ) (hn : φ s ≠ 0) : label f θ s = B.a i (fullTrace f θ p.u s) := by
    obtain ⟨v,hv,he⟩ := hg.subset
      (show label f θ s ∈ Function.support g from left_ne_zero_of_mul hn)
    change label f θ s = B.a i (p.u (label f θ s))
    rw [← he,B.right _ (hq hv)]
  refine ⟨φ,M,hm,hp,fun s hv => hid s (hw hv),?_⟩
  intro s hv hts
  have hval : φ s = fullTrace f θ p.u s := by
    by_contra hn
    have hn' := (isOpen_ne_fun (show Continuous φ from hd.continuous) hsp.continuous).mem_nhds hn
    have hw'' := (hsp.continuous.continuousAt (x := s)) (ho.mem_nhds (hw hv))
    obtain ⟨y,hy,hy₁,hy₂⟩ := ((mem_closure_iff_frequently.mp hts).and_eventually
      (show ∀ᶠ y in 𝓝 s, φ y ≠ fullTrace f θ p.u y ∧ fullTrace f θ p.u y ∈ W from
        inter_mem hn' hw'')).exists
    exact hy₁ (hid y hy₂ (hsupp y hy))
  exact hsupp _ (hval.symm ▸ (B.positive.trans (hq (hk hv)).1).ne')

theorem grid_masks (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hc : IsCompact K) (hk : K ⊆ q.levels) :
    ∃ (Φ : Inlet.Fibre p t → ℝ → ℝ) (M : ℝ), ∀ i, GridMask f θ B K i (Φ i) M := by
  let := Classical.choice (finite_branches B)
  choose Φ N hn using grid_mask q e a hc hk
  refine ⟨Φ,∑ i, N i,fun i => ?_⟩
  refine { hn i with jet := (hn i).jet.shrink zero_lt_one le_rfl ?_ }
  exact (Finset.single_le_sum (fun j _ => (hn j).jet.nn) (Finset.mem_univ i))

end SingleControl.Signed
