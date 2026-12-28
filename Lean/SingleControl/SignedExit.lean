module
public import SingleControl.SignedPersistent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear clearance at both ends of the inlet -/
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


variable {j : LocalizedBoundary.Spatial.Chart Ω (frontier Ω)}

theorem quantitative_exit (dom : Domain Ω Γ) (hd : c.Aligned j)
    (w : @HarmonicLifts p.gates _ _ j)
    {v : ℝ} (hv : v = 1 ∨ v = 2) :
    letI : GatePair := p.gates
    ∃ k > 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial (Cut.outward w) (closure Ω) d,
      x ∈ frontier Ω → k*d ≤ dist x (j.ξ v) := by
  let pa : GatePair := p.gates
  obtain ⟨a,ha,hs,V,hv',ho,hw⟩ := solid_side hd w hv
  let g := Pulse.firstFlow w
  let b := j.ξ v
  let k := 3-2*v
  obtain ⟨C,hC,hc⟩ := increasing_coordinate g ha hs
  obtain ⟨K,hK,hk⟩ := signed_lipschitz ha k
  let Φ (p : ℝ × Plane) := g.Φ (-p.1) p.2
  have hΦ : Continuous Φ := g.joint.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have ht : Tendsto Φ (𝓝 (0,b)) (𝓝 b) := by
    simpa only [Φ,neg_zero,g.identity] using hΦ.tendsto (0,b)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    ((hc.and (ht.eventually hv')).and
      ((continuous_snd.tendsto ((0:ℝ),b)).eventually hk))
  refine ⟨min ε (C/(2*K)),lt_min hε (by positivity),?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε zero_lt_one)] with d hd'
  intro x hx hw'
  by_cases hl : dist x b < ε
  · have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) (d/2)) : dist (r,x) ((0:ℝ),b) < ε := by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
      exact max_lt (by linarith [hd'.1,(lt_min_iff.mp hd'.2).1,hr.2]) hl
    have hh (r : ℝ) (hr : r ∈ Icc (0:ℝ) (d/2)) : g.Φ (-r) x ∈ V ∩ (inlet c)ᶜ :=
      ⟨(he (h r hr)).1.2,cut_remainder hd w hd'.1 hr hx⟩
    have he' := solid_until dom g (ho.inter (inlet_closed c).isOpen_compl)
      (fun z hz hm => (hw z hz hm.1 hm.2).1) hw' (half_pos hd'.1).le hh
    have hr := right_mem_Icc.mpr (half_pos hd'.1).le
    have hq : k*a (g.Φ (-(d/2)) x) ≤ k*a b :=
      (hw _ he' (hh _ hr).1 (hh _ hr).2).2
    have hL : k*a b - k*a x ≤ K*dist x b := (he (h _ hr)).2
    have hR : C*(d/2) ≤ k*a (g.Φ (-(d/2)) x) - k*a x :=
      (he (h _ hr)).1.1 (half_pos hd'.1)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hd'.1.le).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*K)]
    change C*d ≤ dist x b * (2*K)
    nlinarith
  have hr := (lt_min_iff.mp hd'.2).2
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd'.1.le).trans
    ((mul_le_of_le_one_right hε.le hr.le).trans (le_of_not_gt hl))

theorem both_exits (dom : Domain Ω Γ) (hd : c.Aligned j)
    (w : @HarmonicLifts p.gates _ _ j) :
    letI : GatePair := p.gates
    ∃ k > 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial (Cut.outward w) (closure Ω) d,
      x ∈ frontier Ω → k*d ≤ dist x (c.ξ 0) ∧ k*d ≤ dist x (c.ξ c.L) := by
  let pa : GatePair := p.gates
  obtain ⟨a,ha,he⟩ := quantitative_exit dom hd w (Or.inl rfl)
  obtain ⟨b,hb,hf⟩ := quantitative_exit dom hd w (Or.inr rfl)
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [he,hf,eventually_small] with d h₁ h₂ hd'
  intro x hx hw
  have hi : j.ξ 1 = c.ξ 0 := by
    rw [hd.inlet 1 (by constructor <;> norm_num)]
    simp [Arcs.inletPos]
  have hj : j.ξ 2 = c.ξ c.L := by
    rw [hd.inlet 2 (by constructor <;> norm_num)]
    norm_num [Arcs.inletPos]
  rw [← hi,← hj]
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hd'.1.le).trans (h₁ x hx hw),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hd'.1.le).trans (h₂ x hx hw)⟩

end SingleControl.Signed
