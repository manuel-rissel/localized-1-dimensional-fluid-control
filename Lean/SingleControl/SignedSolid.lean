module
public import SingleControl.SignedIncrease
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The harmonic stream on the solid wall next to each inlet end -/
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


open Switched

variable {j : LocalizedBoundary.Spatial.Chart Ω (frontier Ω)}
  {s : Stream} {P : ℝ → ℝ × ℝ}

theorem stream_derivative (hs : s.Realizes j P)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv j.ξ y) = j.rate y • turn (j.n y))
    (t : ℝ) (ht' : t ∈ Ioo (0:ℝ) 5) :
    HasDerivAt (s.ψ ∘ j.ξ) (-(P t).1) t := by
  have hd := ((j.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht')).differentiableAt
    (by simp)).hasDerivAt
  refine ((s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  have h₀ := congrArg (fun v : Vec => v 0) (ht t ht')
  have h₁ := congrArg (fun v : Vec => v 1) (ht t ht')
  simp [vector] at h₀ h₁
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates,h₀,h₁]
  simp only [smul_eq_mul]
  have hh := (eq_div_iff (j.rate_pos t).ne').mp (hs.flux t ht')
  simp [Transit.dot,Extension.field] at hh
  linarith


theorem solid_constant (hd : c.Aligned j) (w : @HarmonicLifts p.gates _ _ j)
    {v r : ℝ} (hr : 0 < r) (hv : v < 3) (hl : r < v) (ho : v ≤ 1 ∨ 2 ≤ r) :
    letI : GatePair := p.gates
    w.first.ψ (j.ξ v) = w.first.ψ (j.ξ r) := by
  let pa : GatePair := p.gates
  have ht : Icc r v ⊆ Ioo (0:ℝ) 5 := fun t h => ⟨hr.trans_le h.1,by linarith [h.2]⟩
  let f := w.first.ψ ∘ j.ξ
  have h (t : ℝ) (ha : t ∈ Icc r v) : HasDerivAt f 0 t := by
    have hf := GatePair.f_off t (by
      intro h; rcases ho with he|he <;> linarith [h.1,h.2,ha.1,ha.2])
    have hg := GatePair.g_off t (by intro h; linarith [h.1,ha.2])
    simpa only [f,GatePair.P₁,hf,hg,sub_zero,neg_zero] using
      stream_derivative w.first_trace hd.oriented t (ht ha)
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hl
    (fun t h' => (h t h').continuousAt.continuousWithinAt)
    (fun t h' => h _ (Ioo_subset_Icc_self h'))
  have he' := (div_eq_iff (sub_pos.mpr hl).ne').mp he.symm
  rw [zero_mul] at he'
  exact sub_eq_zero.mp he'

theorem solid_side (hd : c.Aligned j) (w : @HarmonicLifts p.gates _ _ j)
    {v : ℝ} (hv : v = 1 ∨ v = 2) :
    letI : GatePair := p.gates
    ∃ a : Plane → ℝ, ContDiffAt ℝ ∞ a (j.ξ v) ∧
      0 < (3-2*v) * fderiv ℝ a (j.ξ v) (-(Pulse.firstFlow w).Z (j.ξ v)) ∧
      ∃ V ∈ 𝓝 (j.ξ v), IsOpen V ∧
        ∀ z ∈ frontier Ω, z ∈ V → z ∉ inlet c →
          w.first.ψ z = w.first.ψ (j.ξ v) ∧ (3-2*v)*a z ≤ (3-2*v)*a (j.ξ v) := by
  let pa : GatePair := p.gates
  have hi : v ∈ Ioo (0:ℝ) 5 := by rcases hv with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨a,ha⟩ := j.coordinate_near hi
  have h₀ := ha.self_of_nhds
  have he : a (j.ξ v) = v :=
    let h := h₀.2 (j.wall (j.image hi))
    j.inj h.1 hi h.2
  have hpt : PointsIn j (Pulse.firstFlow w) := by
    intro y hy A hA
    have hi' : y ∈ Ioo (0:ℝ) 5 := by rcases hy with rfl | rfl <;> constructor <;> norm_num
    rw [(Pulse.firstFlow w).agree _ (frontier_subset_closure (j.wall (j.image hi')))]
    exact inlet_signs w.mean.dom hd.oriented _ w.first_trace.harmonic
      (w.extrema hd.oriented j.wall_pair hd.embedded _ (by simp)) y hy A hA
  have he' : a (j.ξ v) ∈ Ioo (v-1) (v+1) := by rw [he]; constructor <;> linarith
  have hb := ha.and (h₀.1.continuousAt.eventually (isOpen_Ioo.mem_nhds he'))
  obtain ⟨V,hV,ho,hm⟩ := _root_.mem_nhds_iff.mp hb
  refine ⟨a,h₀.1,hpt v hv a ha,V,ho.mem_nhds hm,ho,?_⟩
  intro z hz hv' hn
  obtain ⟨⟨_,hc⟩,hv₁,hv₂⟩ := hV hv'
  obtain ⟨hi₁,he₁⟩ := hc hz
  have hs : a z ∉ Icc (1:ℝ) 2 := by
    intro h
    exact hn ⟨_,c.inlet_mem h,(hd.inlet _ h).symm.trans he₁⟩
  rw [he,← he₁]
  rw [show a (j.ξ (a z)) = a z by rw [he₁]]
  rcases hv with rfl|rfl
  · have h : a z < 1 := lt_of_not_ge (fun hn => hs ⟨hn,by linarith⟩)
    exact ⟨(solid_constant hd w hi₁.1 (by norm_num) h (Or.inl le_rfl)).symm,by linarith⟩
  have h : 2 < a z := lt_of_not_ge (fun hn => hs ⟨by linarith,hn⟩)
  exact ⟨solid_constant hd w (by norm_num) (by linarith) h (Or.inr le_rfl),by linarith⟩

end SingleControl.Signed
