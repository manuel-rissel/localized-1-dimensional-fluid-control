module
public import SingleControl.SignedOffBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local invariance for sign-changing and bracket streams -/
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


variable {V : Set Plane} {s : Switched.Stream}

/-- Interior trajectories cannot touch a region of the wall on which
their stream vanishes. The stream need not be harmonic. -/
theorem open_preservation (dom : Domain Ω Γ) (hreg : interior (closure Ω) = Ω)
    (g : Extension.Flow (closure Ω) s.ψ) (ho : IsOpen V)
    (hw : ∀ z ∈ frontier Ω, z ∈ V → s.ψ z = 0)
    (hx : x ∈ Ω) (ht : ∀ r : ℝ, |r| ≤ |t| → g.Φ r x ∈ V) : g.Φ t x ∈ Ω := by
  have hi : Icc (-|t|) |t| ×ˢ {x} ⊆ (fun z : ℝ × Plane => g.Φ z.1 z.2) ⁻¹' V := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    change y = x at hy
    exact hy.symm ▸ ht r (abs_le.mpr hr)
  obtain ⟨A,D,_,hD,ha,hd,hs⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (ho.preimage g.joint.continuous) hi
  have keep : ∀ z ∈ Ω ∩ D, g.Φ t z ∈ closure Ω := by
    intro z hz
    by_contra hn
    have hc : Continuous (g.Φ t) := g.joint.continuous.comp (continuous_const.prodMk continuous_id)
    have hv : s.ψ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(dom.isOpen.inter hD).mem_nhds hz,
        hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hn)] with y hy he
      exact Classical.byContradiction fun h => he (SingleControl.Chart.stay_nonzero g s dom
        (fun v hv => g.agree v hv) hw hy.1 h (fun r hr => @hs (r,y) ⟨ha (abs_le.mp hr),hy.2⟩))
    have hz' : g.Z z = 0 := by
      rw [g.agree _ (subset_closure hz.1)]
      simp [Extension.field,hv.fderiv_eq]
    exact hn ((Hamilton.stationary g hz' t).symm ▸ subset_closure hz.1)
  have hc : Continuous (g.Φ (-t)) :=
    g.joint.continuous.comp (continuous_const.prodMk continuous_id)
  have he : g.Φ (-t) (g.Φ t x) ∈ Ω ∩ D := by
    rw [← g.group,neg_add_cancel,g.identity]
    exact ⟨hx,hd (mem_singleton _)⟩
  apply hreg.subset
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hc.continuousAt.eventually ((dom.isOpen.inter hD).mem_nhds he)] with y hy
  have hm := keep _ hy
  rwa [← g.group,add_neg_cancel,g.identity] at hm

theorem near_wall (dom : Domain Ω Γ) (hreg : interior (closure Ω) = Ω)
    (g : Extension.Flow (closure Ω) s.ψ) (ho : IsOpen V)
    (hw : ∀ z ∈ frontier Ω, z ∈ V → s.ψ z = 0)
    (hx : x ∈ frontier Ω) (hv : x ∈ V) :
    ∀ᶠ t in 𝓝 (0:ℝ), g.Φ t x ∈ frontier Ω ∩ V := by
  have ht : (fun z : ℝ × Plane => g.Φ z.1 z.2) ⁻¹' V ∈ 𝓝 ((0:ℝ),x) :=
    (ho.preimage g.joint.continuous).mem_nhds (by simpa [g.identity] using hv)
  rw [nhds_prod_eq] at ht
  obtain ⟨A,ha,D,hd,h⟩ := mem_prod_iff.mp ht
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp ha
  filter_upwards [ball_mem_nhds (0:ℝ) (half_pos hρ)] with t he
  have h₀ : |t| < ρ/2 := by simpa [mem_ball,Real.dist_eq] using he
  have ht' {r : ℝ} (hr : |r| < ρ) : r ∈ A :=
    hb (by simpa [mem_ball,Real.dist_eq] using hr)
  have stay : ∀ y ∈ Ω ∩ D, g.Φ t y ∈ Ω := fun y hy =>
    open_preservation dom hreg g ho hw hy.1
      (fun r hr => @h (r,y) ⟨ht' (by linarith),hy.2⟩)
  have hxc : x ∈ closure (Ω ∩ D) := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    have hr := mem_closure_iff_nhdsWithin_neBot.mp hx.1
    rwa [inter_comm,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hd)]
  have hc : Continuous (g.Φ t) := g.joint.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨MapsTo.closure (show MapsTo (g.Φ t) (Ω ∩ D) Ω from fun y => stay y) hc hxc,?_⟩,
    @h (t,x) ⟨ht' (by linarith),mem_of_mem_nhds hd⟩⟩
  intro hy
  have hi : ∀ r : ℝ, |r| ≤ |-t| → g.Φ r (g.Φ t x) ∈ V := by
    intro r hr
    rw [← g.group]
    rw [abs_neg] at hr
    exact @h (r+t,x) ⟨ht' ((abs_add_le _ _).trans_lt (by linarith)),mem_of_mem_nhds hd⟩
  have hi' := open_preservation dom hreg g ho hw (interior_subset hy) hi
  rw [← g.group,neg_add_cancel,g.identity] at hi'
  exact hx.2 (by rwa [dom.isOpen.interior_eq])

end SingleControl.Signed
