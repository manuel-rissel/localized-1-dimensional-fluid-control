module
public import SingleControl.Theorems.ScalesBounded
public import SingleControl.EnergyTable

/-! # The one-dimensional bound in the necessity proof of Corollary 5.5 -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar Planar.Interior Shifts
open FlowAnalysis.Separation (mem_iff_all_annihilators_vanish)
open scoped Topology ContDiff

variable {Ω Γ D : Set Plane} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two moments of a compactly supported stream velocity. -/
theorem stream_moments (dom : Domain Ω Γ) (hD : D ⊆ Ω) (f : Tests D) :
    circulation (vortex dom f.val 0) = 0 ∧
    ∀ o, moment o (vortex dom f.val 0) = 4 * ∫ x, f.val x := by
  obtain ⟨hf,hc,hs⟩ := f.property
  have he := vortex_curl dom 0 hf hc
  rw [show move f.val 0 = f.val by funext t; simp [move]] at he
  have key (q : Four) : (∫ x in Ω, q.eval x * curl Ω (vortex dom f.val 0) x) =
      4 * q.radial * ∫ x, f.val x := by
    rw [← four_lap_on_domain q hf hc (hs.trans hD)]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  constructor
  · simpa [circulation,Four.eval] using key ⟨1,0,0,0⟩
  intro o
  let q : Four := ⟨Profile.sq o,-2*o.1,-2*o.2,1⟩
  have hq : q.eval = fun x => Profile.sq (x-o) := by
    funext x
    simp only [q,Four.eval,Profile.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have h := key q
  rw [hq,show q.radial = 1 from rfl,mul_one] at h
  exact h

/-- On a disk the same formula holds for the physical energy functional. -/
theorem angular_stream (dom : Domain Ω Γ) {o : Plane} (ho : diskAt Ω o)
    (hD : D ⊆ Ω) (f : Tests D) :
    Energy.angular dom (energy Ω (vortex dom f.val 0)) = 4 * ∫ x, f.val x := by
  obtain ⟨hc,hm⟩ := stream_moments dom hD f
  exact (Energy.angular_eq dom ho hc).trans (hm o)

/-- For every interior disk all classes are multiples of one fixed
class. The coefficient of the test stream is its integral. -/
theorem rank_one (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (k : Energy.Forcing)
    (H : Set (X Ω)) (h : Energy.Local j (Energy.space dom j k H))
    (ho : IsOpen D) (hn : D.Nonempty) (hd : D ⊆ Ω) :
    let E := Energy.space dom j k H
    ∃ g : Tests D, (∫ x, g.val x) = 1 ∧ ∀ f : Tests D,
      E.mkQ (j (vortex dom f.val 0)) =
        (∫ x, f.val x) • E.mkQ (j (vortex dom g.val 0)) := by
  let E := Energy.space dom j k H
  obtain ⟨_,hc,hs⟩ := Energy.admissible_space dom j k H
  obtain ⟨g,hg,_,h1⟩ := FlowAnalysis.ZeroMeanTests.exists_normalized_test ho hn
  let G : Tests D := ⟨g,hg⟩
  refine ⟨G,h1,fun f => ?_⟩
  rw [← map_smul,← map_smul,← sub_eq_zero,← map_sub,← map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  let b := ∫ x, f.val x
  change vortex dom f.val 0 - b • vortex dom G.val 0 ∈ E.comap j.toLinearMap
  apply (mem_iff_all_annihilators_vanish _ (hc.preimage j.continuous) _).mpr
  intro L hL
  obtain ⟨cf,mf⟩ := stream_moments dom hd f
  obtain ⟨cg,mg⟩ := stream_moments dom hd G
  change (∫ x, G.val x) = 1 at h1
  rw [map_sub,map_smul]
  rcases Energy.moments hc hs h L hL with ⟨d,h'⟩ | ⟨o,_,d,e,h'⟩
  · rw [h',h',cf,cg,mul_zero,smul_zero,sub_zero]
  rw [h',h',cf,cg,mf,mg,h1,smul_eq_mul]
  unfold b
  ring

end SingleControl.Theorems.Scales
