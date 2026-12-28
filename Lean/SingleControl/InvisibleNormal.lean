module
public import SingleControl.InvisibleSource
public import SingleControl.WallReflectionMinimum
public import Boundary.ControlledScalar
public import Boundary.WallBound

/-! # The pure normal velocity control leaves the fluid at rest at terminal time -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open EndpointRank Planar.ArcControl
open scoped ContDiff
variable {a : ℝ} {c : Arcs Ω Γ}

section
variable [pa : GatePair] {d : Chart Ω Γ} {w : HarmonicLifts d} {l : TraceLifts w}

theorem rest (d : Chart Ω Γ) (ν T : ℝ) :
    Endpoint d ν T 0 0 (fun _ => 0) (fun _ => 0) (val Ω 0) := by
  refine ⟨⟨0,0,0,0,continuousOn_const,MemLp.zero,fun _ _ => rfl,fun _ _ =>
    (isCurl_iff _ _).mpr (map_zero _),continuousOn_const,fun _ _ _ => MemLp.zero,
    Reflection.zero_momentum Ω ν T,?_,?_⟩,rfl,(map_zero _).symm⟩
  · exact fun _ _ => (normalTrace_zero_iff _ _).mpr (Submodule.zero_mem _)
  · apply Eventually.of_forall
    intro t i q hq hk
    simp only [Pi.zero_apply,zero_mul,mul_zero,integral_zero]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx,Pi.zero_apply,zero_mul,zero_mul,zero_add]

theorem normal_curl_zero (hν : 0 < ν) (hT : 0 < T) {α : ℝ → ℝ} (hα : Continuous α)
    (s : ScalarSegment l ν 0 T 0 0 α (fun _ => 0)) (hg : s.graphBound) : s.z T = 0 := by
  obtain ⟨V,hV,hg⟩ := hg
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier hα (continuous_const (y := (0:ℝ))) hV hg
  let U := l.motion α (fun _ => 0) s.z
  have hn (t : ℝ) : NormalTrace d (α t) 0 ((U t).val 0) :=
    l.velocity.recover_normal w.mean.dom.curl_bijective _ _ _
  have hc (t : ℝ) : IsCurl (U t) (s.z t) := by
    have h := l.velocity.recover_curl w.mean.dom.curl_bijective (α t) 0 (s.z t + (0:ℝ) • l.scalar.value)
    exact (show s.z t + (0:ℝ) • l.scalar.value = s.z t by simp) ▸ h
  have hl : ∀ᵐ t ∂τ, LiftGraph (s.z t) (V t) 0 := by
    filter_upwards [hg] with t ht
    exact ⟨contDiff_const,_,_,ht,by simp,by simp [Spatial.gradient]⟩
  have hi := (drift_memLp hM s.continuous).sub (hV.const_smul ν)
  have he := s.curl_increment hT s.continuous hc hl (M := fun t => M t (s.z t))
    (hE.mono (fun t ht => curl_stress w.mean.dom (U t) (hn t) (hc t) _ (ht (s.z t))))
    (by simp only [Pi.zero_apply,map_zero,add_zero]; exact hi)
  have hd : ∀ᵐ t ∂τ, DriftMultiplier (M t) := by
    filter_upwards [hE] with t ht
    refine ⟨(U t).val 0,ht,fun q hq hk hs => ?_⟩
    rw [gradTest,inner_ofTest]
    exact (hn t).divergence_free q hq hk hs
  have hp : WallPath ν T M s.z V (fun _ => 0) :=
    ⟨s.continuous,hl,hV,hd,hM,by simp only [Pi.zero_apply,map_zero,add_zero] at he; exact he⟩
  apply hp.zero w.mean.dom hν.le _ (Eventually.of_forall (fun _ _ _ => rfl)) (right_mem_Icc.mpr hT.le)
  rw [s.initial,map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω)

end

theorem pure_normal (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (u : space a T true) :
    wallEnd p 0 ν a T 0 0 u 0 := by
  let pa : GatePair := p.gates
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have hΩ := Wall.whole_wall dom
  obtain ⟨w⟩ := hΩ.harmonic_lifts hΩ.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨l⟩ := w.trace_lifts hΩ hd.oriented
  have hT := ha.trans hat
  have hf : MemLp (0 : ℝ → H Ω) 2 τ := MemLp.zero
  obtain ⟨_,hu⟩ := l.endpoints hν hT le_rfl 0 0 hf u.val (fun (_ : Unit) _ => 0)
    u.val.contDiff (fun _ => contDiff_const) continuous_const (by simp; exact continuous_const)
  rw [sub_self] at hu
  obtain ⟨s,hg,_⟩ := hu ()
  have hz := normal_curl_zero hν hT u.val.contDiff.continuous s hg
  obtain ⟨r,hr⟩ := s.active u.val.contDiff.continuous continuous_const
    (u.property.1.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha.le))) (by simp)
  rw [hz,map_zero] at hr
  refine ⟨⟨r.U,r.u,r.ω,r.Dω,r.continuous,r.energy,r.value,r.curl,
    r.curl_continuous.mono Ioc_subset_Icc_self,fun b hb i =>
      (r.curl_energy i).mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo hb.le le_rfl)),
    ?_,?_,?_⟩,r.initial.trans (map_zero _),hr⟩
  · intro φ hφ hk hs hd χ hχ hχk hχs
    have hr := r.initialFormula hT hf φ hφ hk hs hd χ hχ hχk hχs
    exact ⟨hr.1,hr.2.1,r.momentum φ hφ hk hs hd χ hχ hχk hχs⟩
  · intro t ht ψ hψ hk
    refine (r.normal t ht ψ hψ hk).trans ((p.normal_integral hd (u.val t) 0 hψ.continuous).trans ?_)
    simp [Planar.Wall.q₀]
  · filter_upwards [r.vorticity] with t ht
    intro i ψ hψ hk
    simpa using ht i ψ hψ hk

end SingleControl.Invisible
