module
public import SingleControl.ConeScalarLift
public import SingleControl.Evolution
public import Boundary.ControlledScalar

/-! # A common endpoint for the variational and physical solutions -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 720000
open Planar.ArcControl Planar.InletProof
variable [pa : GatePair]
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {d : Chart Ω (frontier Ω)} {w : HarmonicLifts d} {j : TraceLifts w}
  {ν K T M s D : ℝ} {F Z : ℝ → H Ω} {x : X Ω}
  {α β φ : ℝ → ℝ} {g : Signals c D} {l : VelocityInterpolation Ω K}
variable {w₀ : H Ω} {v : V Ω T} {U : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)}
  {G : Lp (H1 Ω) 2 (time T)}

omit pa in
theorem end_zero (hα : Continuous α) (hs : tsupport α ⊆ Icc s T) : α T = 0 := by
  have hi := interior_maximal ((subset_tsupport α).trans hs) hα.isOpen_support
  rw [interior_Icc] at hi
  exact Function.notMem_support.mp fun hn => (lt_irrefl T) (hi hn).2

theorem active_end (a : ScalarSegment j ν s (s+D) F x (fun _ => 0) (Wall.scale α))
    (ha : a.graphBound) (h : Domain Ω Γ) (hd : c.Aligned d)
    (hφ : SingleControl.Inlet.Trace c φ) (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ))
    (hν : 0 < ν) (hD : 0 < D) (hα : Continuous α) (hs : tsupport α ⊆ Icc s (s+D))
    (hf : MemLp F 2 (volume.restrict (Icc s (s+D))))
    (hg : ∀ᵐ t ∂time D, ⇑(g t) =ᵐ[Inlet.ds c] fun y => α (s+t) * φ y)
    {f' : Lp (H Ω) 2 (time D)} (hf' : ⇑f' =ᵐ[time D] fun t => F (s+t))
    {u : V Ω D} (b : Solution l ν (val Ω x)
      (fun t => liftBackground j (fun _ => 0) (Wall.scale α) (s+t))
        f' (wallSignal h c D g) u U) :
    U D = val Ω (reconstruction h.curl_bijective (a.z (s+D))) := by
  obtain ⟨M,hM,hz⟩ := scaled_bounded j hα s D
  have hβ : Continuous (Wall.scale α) := continuous_const.mul hα
  have h₀ : Wall.scale α s = 0 := by rw [Wall.scale,zero_before hα hs s le_rfl,mul_zero]
  have h₁ : Wall.scale α (s+D) = 0 := by rw [Wall.scale,end_zero hα hs,mul_zero]
  refine (segment_solution a ha h hD continuous_const hβ hf
    (hg.mono fun t ht => lift_green j hd hφ hp α _ ht) hz h₀ l hf').elim ?_
  intro v' hv
  have he := (b.unique hv h hν hz hM).1 (right_mem_Icc.mpr hD.le)
  exact he.trans (by dsimp only; rw [recovered,totalCurl,h₁,zero_smul,add_zero])

omit pa in
theorem scale_support (hs : tsupport α ⊆ Icc s T) : tsupport (Wall.scale α) ⊆ Icc s T := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact hs (subset_tsupport α (show α t ≠ 0 from fun hz => ht (by simp [Wall.scale,hz])))

theorem make_active (j : TraceLifts w) (hν : 0 < ν) (hD : 0 < D)
    (x : X Ω) (hf : MemLp F 2 (volume.restrict (Icc s (s+D))))
    (hα : ContDiff ℝ ∞ α) :
    ∃ a : ScalarSegment j ν s (s+D) F x (fun _ => 0) (Wall.scale α), a.graphBound := by
  have hβ : ContDiff ℝ ∞ (Wall.scale α) := contDiff_const.mul hα
  obtain ⟨_,_,he⟩ := j.evolution hν hD x F (hf.comp_measurePreserving (shift_preserves s D))
    (fun _ => 0) (fun _ : Unit => Wall.scale α) contDiff_const (fun _ => hβ)
    (hβ.continuous.comp continuous_snd) ((hβ.continuous_deriv (by simp)).comp continuous_snd)
  exact (he ()).imp fun _ hi => hi.1

omit pa in
theorem energy_force {x : H Ω} {Y : ℝ → H Ω}
    (a : EnergyVelocity Ω ν T x Y) (hf : Y =ᵐ[time T] F) :
    ∃ b : EnergyVelocity Ω ν T x F, b.U = a.U := by
  refine ⟨⟨a.U,a.w,a.continuous,a.initial,a.tangent,a.energy,a.agrees,?_⟩,rfl⟩
  intro K' l' t ht z
  refine (a.equation l' t ht z).trans (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr ?_ ht))
  filter_upwards [hf] with r hr
  rw [velocityRHS_apply,velocityRHS_apply,hr]

theorem initial_endpoint (b : Solution l ν w₀ Z f G v U)
    (d : Chart Ω (frontier Ω)) (h : Domain Ω Γ)
    (hν : 0 < ν) (hs : 0 < s) (he : s ≤ T)
    (hz : ∀ᵐ t ∂time s, Z t = 0) (hg : ∀ᵐ t ∂time s, G t = 0)
    (hf : ⇑f =ᵐ[time T] F) :
    Endpoint d ν s w₀ F (fun _ => 0) (fun _ => 0) (U s) := by
  obtain ⟨a,ha,_⟩ := b.free_prefix hs.le he hz hg
  have hf' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right he) hf
  obtain ⟨a',ha'⟩ := energy_force a hf'
  have hm := ((Lp.memLp f).ae_eq hf).mono_measure
    (Measure.restrict_mono_set _ (Icc_subset_Icc_right he))
  have h' := domain_whole_wall h
  exact (show a'.U s = U s from congrFun (ha'.trans ha) s) ▸
    a'.endpoint h' (h'.strong_evolution hν) hm d
end SingleControl.Cone.Rough
