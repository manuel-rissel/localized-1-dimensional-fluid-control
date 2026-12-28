module

public import SingleControl.Theorems.PrimalWallPulse

/-! # Energy closure at a fixed time by launching just before the endpoint -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Multiple Passage WallEvolution DiskControl
open SingleControl.UniformReturn (Window)
open SingleControl.UniformReturn.Bounded (Parameters)
open scoped Topology

variable {Ω Γ : Set Plane} {ι K : Type} [Fintype ι] [MetricSpace K] [CompactSpace K]
  {T ν : ℝ} {F : ℝ → H Ω} {w : ι → X Ω} {v : X Ω}
  {y U : C(K,X Ω)} {kind : Energy.Forcing}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem final_jump (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    {R : ℝ} (q : Parameters Ω ν ν R T)
    (hz : energy Ω v ∈ UniformReturn.Bounded.translations dom w hν ν R T)
    (hu : U ∈ family K q.ν T y q.F w) (A : C(K,ℝ))
    {ε r : ℝ} (heps : 0 < ε) (hr : 0 < r) :
    ∃ Z ∈ family K q.ν T y q.F w, ∃ Y : C(K,X Ω), dist Y U < r ∧
      dist (project K Ω Z) (project K Ω (Y + A • ContinuousMap.const K v)) < ε := by
  have hq := hν.trans_le q.band.1
  obtain ⟨J,hJ,he⟩ := earlier dom hq hT q.mem hu
  obtain ⟨δ,hδ,h⟩ := jump dom q (w := w) (hν := hν) (v := v) hz hJ A heps
  have hsmall : ∀ᶠ a in 𝓝[<] T, 0 < a ∧ a < T ∧ T-a < δ := by
    filter_upwards [(eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin,
      (eventually_gt_nhds (sub_lt_self T hδ)).filter_mono nhdsWithin_le_nhds] with a ha hb hd
    exact ⟨ha,hb,sub_lt_comm.mp hd⟩
  obtain ⟨a,⟨ha,hb,hd⟩,Y,hY,hJ',hclose⟩ := (hsmall.and (he r hr)).exists
  obtain ⟨Z,hZ,herr⟩ := h a T ⟨ha.le,hb,le_rfl⟩ hd Y hJ'
  exact ⟨Z,joined dom hq q.mem ha hb hY hZ,Y,hclose,herr⟩

theorem shift_at (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    {R : ℝ} (q : Parameters Ω ν ν R T)
    (hz : energy Ω v ∈ UniformReturn.Bounded.translations dom w hν ν R T)
    (hu : U ∈ family K q.ν T y q.F w) (A : C(K,ℝ)) :
    project K Ω (U + A • ContinuousMap.const K v) ∈ reached (family K q.ν T y q.F w) := by
  unfold reached
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf := half_pos hε
  let Φ (Y : C(K,X Ω)) := project K Ω (Y + A • ContinuousMap.const K v)
  have hΦ : Continuous Φ := (project K Ω).continuous.comp (continuous_id.add continuous_const)
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp
    (hΦ.continuousAt (x := U)) _ hhalf
  obtain ⟨Z,hZ,Y,hclose,herr⟩ := final_jump dom hν hT q hz hu A hhalf hr
  refine ⟨project K Ω Z,mem_image_of_mem (project K Ω) hZ,?_⟩
  rw [dist_comm]
  exact (dist_triangle _ (Φ Y) _).trans_lt
    ((add_lt_add herr (hc hclose)).trans_eq (add_halves ε))

/-- For the fixed body force, uniform translations can be appended to
any reachable family. The convergence here is in the energy norm. -/
theorem energy_shift (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hv : v ∈ Energy.space dom (Energy.identity Ω) kind (range w))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : U ∈ family K ν T y F w) (A : C(K,ℝ)) :
    project K Ω (U + A • ContinuousMap.const K v) ∈ reached (family K ν T y F w) := by
  let R := Real.sqrt (∫ t in (0:ℝ)..T, ‖F t‖^2)
  have hm : (∫ t in (0:ℝ)..T, ‖F t‖^2) ≤ R^2 := by
    unfold R
    rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le
      (fun t _ => sq_nonneg ‖F t‖))]
  let q : Parameters Ω ν ν R T := ⟨ν,⟨le_rfl,le_rfl⟩,F,hf,hm⟩
  have hz : energy Ω v ∈ UniformReturn.Bounded.translations dom w hν ν R T :=
    UniformReturn.Bounded.translated_one dom hw hν ν R T kind hv
  exact shift_at dom hν hT q (w := w) hz hu A

end SingleControl.Theorems.PrimalWall
