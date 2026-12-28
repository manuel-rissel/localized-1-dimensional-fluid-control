module

public import Planar.Approximation.Profiles
public import Boundary.FreeSolution
public import Boundary.Standard

/-! # Proposition 3.3 on the bounded domain -/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData Planar.FreeControl Planar.Interior.Multiple
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι : Type} [Fintype ι] {P : Profiles c ι}
  {ν T a b : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1800000

/-- Extend the *same* controls to time T. Uniqueness on the controlled
interval identifies the value at the switch. Restarting there identifies
the free tail with the velocity energy solution. This also provides a
single weak flux identity across the switch. -/
theorem continue_run (hν : 0 < ν) (hf : MemLp F 2 τ) (hb : b ∈ Ioo 0 T)
    {v : Solenoidal Ω} (hv : v ∈ before P ν x F b)
    (e : EnergyVelocity Ω ν (T-b) v.val (fun r => F (b+r)))
    {w : X Ω} (hw : val Ω w = e.U (T-b)) :
    w ∈ attainable P ν T x F := by
  obtain ⟨a,ha,α,hα,e₀,y,hy,z₀,W₀,u₀,h₀,hs,he⟩ := hv
  have haT := ha.2.trans hb.2
  have hload : Continuous (volumeLoad P.body a α) :=
    (hα.load P.body a).comp ((continuous_const (y := ())).prodMk continuous_id)
  have hF := (shift hf ha.1.le le_rfl).add (continuous_mem hload.continuousOn)
  obtain ⟨z,W,u,h⟩ := (profile_controls P hα (T-a)).exists_solution hν
    (sub_pos.mpr haT) hF () (curl Ω y)
  have heq := ((profile_controls P hα (b-a)).unique (p := ()) hν
    (sub_nonneg.mpr ha.2.le) (restrict_solution h (sub_le_sub_right hb.2.le a)) h₀).2.2
  have hba := sub_nonneg.mpr ha.2.le
  have hb' := sub_le_sub_right hb.2.le a
  have hstart : u 0 = tangentJet y := (heq (left_mem_Icc.mpr hba)).trans hs
  have hswitch : (u (b-a)).val 0 = v.val := by rw [heq (right_mem_Icc.mpr hba),he]
  have hoff (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) : a+t ∉ Ioo a b :=
    fun h' => by linarith [ht.1,h'.2]
  have hn (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) : wallLoad P.normal a α t = 0 :=
    wall_off hα () _ (hoff t ht)
  have hp (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) : wallLoad P.scalar a α t = 0 :=
    wall_off hα () _ (hoff t ht)
  have hj (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) :
      ((fun r => F (a+r)) + volumeLoad P.body a α) t = F (b+(t-(b-a))) := by
    rw [Pi.add_apply,volume_off hα () _ (hoff t ht),add_zero,show b+(t-(b-a)) = a+t by ring]
  have ht := free_tail (J := fun r => F (b+r)) h ⟨hba,hb'⟩ hj hn hp
  rw [sub_sub_sub_cancel_right] at ht
  let q := reconstruction dom.curl_bijective (z (b-a))
  have hq : val Ω q = v.val := by
    have hg := zero_recover (h.normal (b-a) ⟨hba,hb'⟩) (h.curl (b-a) ⟨hba,hb'⟩)
      (fun r _ => congrFun (hn _ (left_mem_Icc.mpr hb')) r)
    rw [hg] at hswitch
    exact hswitch
  have hu : (u (T-a)).val 0 = val Ω w := by
    have hm : ∃ e' : EnergyVelocity Ω ν (T-b) (val Ω q) (fun r => F (b+r)),
        e'.U (T-b) = val Ω w := by
      rw [hq]
      exact ⟨e,hw.symm⟩
    obtain ⟨e',he'⟩ := hm
    have hc : curl Ω q = z (b-a) := curl_reconstruction _ _
    rw [← hc] at ht
    have hv := tail_identity c hν (sub_pos.mpr hb.2) (shift hf hb.1.le le_rfl) q ht e'
    rw [show b-a+(T-b) = T-a by ring,he'] at hv
    exact hv
  exact ⟨a,⟨ha.1,haT⟩,α,hα.admissible ha.1 hb.2 (),
    fun i => (hα.support () i).trans (Icc_subset_Icc_right hb.2.le),
    e₀,y,hy,z,W,u,h,hstart,hu⟩

/-- Both volume and boundary profiles are arbitrary. The target,
observations, and tolerance are chosen after (3.5). -/
theorem proposition_3_3 (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Hypothesis P ν T x F)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : X Ω →L[ℝ] E) (v : X Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ attainable P ν T x F, ‖w-v‖ < ε ∧ L w = L v := by
  let i := (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL
  have hi : DenseRange i := dense_reconstruction _ (TestSpace Ω) (testSpace_dense dom.isOpen)
  refine match_of_uniform i hi id isometry_id (comparison dom) (before P ν x F) _
    ?_ (uniform_of_approximation hν hf hu) L v ε hε
  intro K hK η hη
  obtain ⟨S,hS,_,hdiag⟩ := FreeControl.lemma_A_1_iii dom hν hT.le hf
  obtain ⟨δ,hδ,hd⟩ := hdiag (i '' K) (hK.image i.continuous) η hη
  obtain ⟨b,hb,hb'⟩ := switch hT hδ
  obtain ⟨A,hA⟩ := FreeControl.lemma_3_2_i dom hν hf hb.1.le hb.2 le_rfl
  refine ⟨b,hb,A,?_,?_⟩
  · intro z hz
    obtain ⟨e,he⟩ := (Link.positive hb.2).mp (hS b T hb.1.le hb.2.le le_rfl (i z))
    have ha : A (comparison dom b z) = S T b (i z) :=
      val_injective dom.isOpen (((hA (comparison dom b z)).2 e).trans he.symm)
    rw [ha]
    exact hd b T hb.1.le hb.2.le le_rfl hb' _ ⟨z,hz,rfl⟩
  · intro z hz
    obtain ⟨e,he⟩ := (hA z).1
    exact ⟨A z,continue_run hν hf hb hz e he,rfl⟩


/-- A volume family with homogeneous boundary data. -/
def Profiles.interior (c : Wall dom) (W : ι → H Ω) : Profiles c ι :=
  ⟨W,0,0,fun _ => contDiff_const,fun _ => contDiff_const,
    fun _ => by simp [Wall.Balanced,Wall.restriction]⟩

/-- Physical body force on the original time interval. -/
def total (F : ℝ → H Ω) (W : ι → H Ω) (α : ι → ℝ → ℝ) (t : ℝ) :=
  F t + ∑ i, α i t • W i

variable {W : ι → H Ω} {α : ι → ℝ → ℝ}

theorem total_mem (hf : MemLp F 2 τ) (W : ι → H Ω)
    (hs : ∀ i, ContDiff ℝ ∞ (α i)) : MemLp (total F W α) 2 τ := by
  have hc : Continuous (fun t => ∑ i, α i t • W i) :=
    continuous_finsetSum _ fun i _ => (hs i).continuous.smul continuous_const
  exact hf.add (continuous_mem hc.continuousOn)

/-- Equivalence of the piecewise vorticity formulation on p. 15 with a
single energy solution driven by the given volume profiles. -/
theorem interior_run_iff (c : Wall dom) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (ha : a ∈ Ioo 0 T) (hs : ∀ i, ContDiff ℝ ∞ (α i))
    (ht : ∀ i, tsupport (α i) ⊆ Icc a T)
    (e : EnergyVelocity Ω ν T x.val (total F W α)) (v : H Ω) :
    Run (Profiles.interior c W) ν a T x F α v ↔ e.U T = v := by
  have hF := total_mem hf W hs
  have h₀ : EqOn (total F W α) F (Icc 0 a) := by
    intro t he
    have hz (i) : α i t = 0 := by
      have hi := interior_maximal ((subset_tsupport _).trans (ht i))
        (hs i).continuous.isOpen_support
      rw [interior_Icc] at hi
      exact Function.notMem_support.mp (fun h => he.2.not_gt (hi h).1)
    simp [total,hz]
  obtain ⟨e₁,h₁,_⟩ := e.restrict_time ha.2.le
  obtain ⟨e₂,h₂,_⟩ := force_eq h₀ e₁
  have h₂' : e₂.U a = e.U a := congrFun (h₂.trans h₁) a
  let J (t : ℝ) := total F W α (a+t)
  have hN : wallLoad (fun _ : ι => 0) a α = 0 := by
    funext t y
    simp [wallLoad]
  have htail (y : X Ω) (hy : val Ω y = e.U a) :
      ∃ d : EnergyVelocity Ω ν (T-a) (val Ω y) J, d.U (T-a) = e.U T := by
    rw [hy]
    obtain ⟨d,hd,_⟩ := e.restart dom hF (Ioo_subset_Icc_self ha)
    refine ⟨d,?_⟩
    rw [hd]
    dsimp only
    rw [add_sub_cancel]
  unfold Run
  change (∃ e₀ : EnergyVelocity Ω ν a x.val F, ∃ y : X Ω, e₀.U a = val Ω y ∧
    ∃ z G u, WallData.Solution dom ν (T-a) J
      (wallLoad (fun _ : ι => 0) a α) (wallLoad (fun _ : ι => 0) a α) (curl Ω y) z G u ∧
      u 0 = tangentJet y ∧ (u (T-a)).val 0 = v) ↔ _
  rw [hN]
  have hD := sub_pos.mpr ha.2
  have hj : MemLp J 2 (volume.restrict (Icc 0 (T-a))) := shift hF ha.1.le le_rfl
  constructor
  · rintro ⟨e₀,y,hy,z,G,u,h,_,hv⟩
    have hi := (e₀.unique e₂ dom hν
      (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ha.2.le)))).1
      (right_mem_Icc.mpr ha.1.le)
    obtain ⟨d,hd⟩ := htail y (hy.symm.trans (hi.trans h₂'))
    exact hd.symm.trans ((tail_identity c hν hD hj y h d).symm.trans hv)
  intro hv
  have he := dom.strong_evolution hν
  have hy := e.strong_value dom he hF a (Ioo_subset_Ioc_self ha)
  let y := strongValue Ω (e.U a)
  obtain ⟨d,hd⟩ := htail y hy
  obtain ⟨p⟩ := he _ hD y J hj d
  have h := of_curl_path dom hD.le p
  refine ⟨e₂,y,h₂'.trans hy.symm,p.z,p.G,_,h,?_,(tail_identity c hν hD hj y h d).trans
    (hd.trans hv)⟩
  change dom.tangent (p.z 0) = _
  rw [show p.z 0 = curl Ω y from h.initial,Domain.tangent,reconstruction_curl]

/-- In the interior case this gives (2.3) directly for the original
velocity equation, including the momentum equation and both wall traces
on the entire time interval. -/
theorem proposition_3_3_interior (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Hypothesis (Profiles.interior c W) ν T x F)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : X Ω →L[ℝ] E) (v : X Ω) (ε : ℝ) (hε : 0 < ε) (chart : Chart Ω Γ) :
    ∃ α : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i) ∧ tsupport (α i) ⊆ Ioo 0 T) ∧
      ∃ w : X Ω, Endpoint chart ν T x.val (total F W α) (fun _ => 0) (fun _ => 0)
        (val Ω w) ∧ ‖w-v‖ < ε ∧ L w = L v := by
  obtain ⟨w,⟨a,ha,α,hα,hs,h⟩,hw,hL⟩ := proposition_3_3 hν hT hf hu L v ε hε
  have hF := total_mem hf W (α := α) (fun i => (hα i).1)
  obtain ⟨e⟩ := dom.exists_energy_velocity hT hν x.val x.property _ hF
  have he := (interior_run_iff c hν hf ha (fun i => (hα i).1) hs e _).mp h
  refine ⟨α,hα,w,?_,hw,hL⟩
  rw [← he]
  exact e.endpoint dom (dom.strong_evolution hν) hF chart

end Planar.Approximation.Bounded
