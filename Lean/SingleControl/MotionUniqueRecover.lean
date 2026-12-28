module
public import SingleControl.MotionUniqueSplice

/-!
# The physical trajectory on both sides of the restart

The first lemma transports the actual arclength data as in
SingleControl.Evolution. The active and free solutions retain all
intermediate velocity values of the variational solution.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
  {φ : ℝ → ℝ} (h : Trace c φ) (hne : ∃ z, φ z ≠ 0)
  {d : Chart Ω (frontier Ω)} (hd : c.Aligned d)
  {ν T b : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} {x : H Ω}

include hd in
theorem recover_motion
    (s : @Spatial.Solution (pair p h hne) Ω (frontier Ω) d ν T F (fun _ => 0) (scale α)) :
    ∃ m : Motion p φ ν T F α, m.U =
      @Spatial.Solution.U (pair p h hne) Ω (frontier Ω) d ν T F (fun _ => 0) (scale α) s := by
  let pa : GatePair := pair p h hne
  refine ⟨⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,s.curl_continuous,
    s.curl_energy,s.momentum,?_,?_⟩,rfl⟩
  · intro t ht ψ hψ hk
    refine (s.normal t ht ψ hψ hk).trans (Eq.trans ?_
      ((p.normal_integral hd (α t) 0 hψ.continuous).trans ?_))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      simp only [zero_smul,zero_add,add_zero,Prod.smul_fst,smul_eq_mul]
      change ψ (d.ξ z) * (2/3 * α t * (3/2 * (@GatePair.g p.gates z - @GatePair.f p.gates z))) =
        ψ (d.ξ z) * (α t * (@GatePair.g p.gates z - @GatePair.f p.gates z))
      ring
    · simp [Planar.Wall.q₀]
  · filter_upwards [s.vorticity] with t ht
    intro i ψ hψ hk
    have hn : ContDiff ℝ ∞ (fun z => c.n z i) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp c.regular
    have he' := (on_arcs h).scale (α t)
    refine (ht i ψ hψ hk).trans (Eq.trans ?_ (he'.weighted (fun z => ψ (c.ξ z) * c.n z i)
      (fun z => ψ (d.ξ z) * d.n z i) ((hψ.comp c.smooth).mul hn) ?_ ?_))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      change _ * (scale α t * pull c ((3/2:ℝ) • φ) z) = _
      simp only [map_smul,Pi.smul_apply,scale,smul_eq_mul]
      ring
    · intro z hz
      rw [hd.inlet z (Ioo_subset_Icc_self hz),hd.normal z (Ioo_subset_Icc_self hz)]
    · intro z hz
      right
      have ho : c.outletPos z ∉ Ioo 0 c.L :=
        fun hm => by linarith [hm.2,(c.outlet_iff.mpr hz).1,c.gap]
      simp [h.off _ ho]

end SingleControl.Wall

namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl Planar.InletProof
variable [pa : GatePair]
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {d : Chart Ω (frontier Ω)} {w : HarmonicLifts d} {j : TraceLifts w}
  {ν K T M s D : ℝ} {F Z : ℝ → H Ω} {x : X Ω}
  {α β φ : ℝ → ℝ} {g : Signals c D} {l : VelocityInterpolation Ω K}
variable {w₀ : H Ω} {v : V Ω T} {U : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)}
  {G : Lp (H1 Ω) 2 (time T)}

theorem active_matches (a : ScalarSegment j ν s (s+D) F x (fun _ => 0) (Wall.scale α))
    (ha : a.graphBound) (h : Domain Ω Γ) (hd : c.Aligned d)
    (hφ : SingleControl.Inlet.Trace c φ) (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ))
    (hν : 0 < ν) (hD : 0 < D) (hα : Continuous α) (hs : tsupport α ⊆ Icc s (s+D))
    (hf : MemLp F 2 (volume.restrict (Icc s (s+D))))
    (hg : ∀ᵐ t ∂time D, ⇑(g t) =ᵐ[Inlet.ds c] fun y => α (s+t) * φ y)
    {f' : Lp (H Ω) 2 (time D)} (hf' : ⇑f' =ᵐ[time D] fun t => F (s+t))
    {u : V Ω D} (b : Solution l ν (val Ω x)
      (fun t => liftBackground j (fun _ => 0) (Wall.scale α) (s+t))
        f' (wallSignal h c D g) u U) :
    EqOn U (fun t => recovered h (totalCurl a) (s+t)) (Icc 0 D) := by
  obtain ⟨M,hM,hz⟩ := scaled_bounded j hα s D
  have hβ : Continuous (Wall.scale α) := continuous_const.mul hα
  have h₀ : Wall.scale α s = 0 := by rw [Wall.scale,zero_before hα hs s le_rfl,mul_zero]
  refine (segment_solution a ha h hD continuous_const hβ hf
    (hg.mono fun t ht => lift_green j hd hφ hp α _ ht) hz h₀ l hf').elim ?_
  intro v' hv
  exact (b.unique hv h hν hz hM).1

theorem initial_solution (b : Solution l ν w₀ Z f G v U)
    (d : Chart Ω (frontier Ω)) (h : Domain Ω Γ)
    (hν : 0 < ν) (hs : 0 < s) (he : s ≤ T)
    (hz : ∀ᵐ t ∂time s, Z t = 0) (hg : ∀ᵐ t ∂time s, G t = 0)
    (hf : ⇑f =ᵐ[time T] F) :
    ∃ r : Spatial.Solution d ν s F (fun _ => 0) (fun _ => 0), r.U = U ∧ r.U 0 = w₀ := by
  obtain ⟨a,ha,_⟩ := b.free_prefix hs.le he hz hg
  have hf' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right he) hf
  obtain ⟨a',ha'⟩ := energy_force a hf'
  have hm := ((Lp.memLp f).ae_eq hf).mono_measure
    (Measure.restrict_mono_set _ (Icc_subset_Icc_right he))
  have h' := domain_whole_wall h
  obtain ⟨r,hr⟩ := a'.solution h' (h'.strong_evolution hν) hm d
  exact ⟨r,hr.trans (ha'.trans ha),(congrFun hr 0).trans a'.initial⟩

end SingleControl.Cone.Rough
