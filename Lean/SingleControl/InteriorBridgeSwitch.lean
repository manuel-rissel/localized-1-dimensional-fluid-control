module
public import Planar.Approximation.Bounded
public import SingleControl.PeriodicMatching

/-! # Preserving the controls in the bounded-domain endpoint construction -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Approximation Planar.Approximation.Bounded
open Planar.WallData Planar.FreeControl Planar.Interior.Multiple
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι Q : Type} [Fintype ι] [MetricSpace Q] {P : Profiles c ι}
  {ν T a b ε : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Lemma 3.2(iii) in the variables of the approximation hypothesis. -/
theorem switched (hν : 0 < ν) (hf : MemLp F 2 τ)
    (ha : a ∈ Ioo 0 b) (hb : b ∈ Ioo 0 T)
    {α : Q → ι → ℝ → ℝ} (h : Signals a b α) (P : Profiles c ι) (x : Solenoidal Ω) :
    ∃ U : C(Q,Solenoidal Ω), ∀ p v, Run P ν a b x F (α p) v → v = (U p).val := by
  have hz (p : Q) (r : ℝ) (hr : a+r ∉ Ioo a b) :
      wallLoad P.normal a (α p) r = 0 := wall_off h p _ hr
  obtain ⟨y,A,_,hy,hA,hout⟩ := WallData.lemma_3_2_iii
    (η := fun p => volumeLoad P.body a (α p)) (profile_controls P h (b-a)) hν ha.1 ha.2 hb.2.le
    hf (h.load P.body a) (fun p t _ => congrFun (hz p 0 (by simp)) t)
    (fun p t _ => congrFun (hz p (b-a) (by simp)) t) x
  refine ⟨⟨fun p => ⟨val Ω (A p),val_mem Ω _⟩,hA.subtype_mk _⟩,?_⟩
  rintro p v ⟨e,y',he,z,W,u,hs,_,ht⟩
  have hey := val_injective dom.isOpen (he.symm.trans (hy e))
  subst y'
  rw [← ht,((hout p).2 _ _ _ hs).2]
  rfl

/-- Restart on the free interval while retaining the very same coefficients.
The set-valued continuation lemma forgets this information. -/
theorem preserve (hν : 0 < ν) (hf : MemLp F 2 τ)
    (ha : a ∈ Ioo 0 b) (hb : b ∈ Ioo 0 T)
    {α : ι → ℝ → ℝ} (hs : Signals a b (fun _ : Unit => α))
    {v : Solenoidal Ω} (hr : Run P ν a b x F α v.val)
    (e : EnergyVelocity Ω ν (T-b) v.val (fun r => F (b+r))) :
    Run P ν a T x F α (e.U (T-b)) := by
  obtain ⟨e₀,y,hy,z₀,W₀,u₀,h₀,hstart,hend⟩ := hr
  have hload : Continuous (volumeLoad P.body a α) :=
    (hs.load P.body a).comp ((continuous_const (y := ())).prodMk continuous_id)
  have hF := (shift hf ha.1.le le_rfl).add (continuous_mem hload.continuousOn)
  obtain ⟨z,W,u,h⟩ := (profile_controls P hs (T-a)).exists_solution hν
    (sub_pos.mpr (ha.2.trans hb.2)) hF () (curl Ω y)
  have hd : b-a ∈ Icc 0 (T-a) := ⟨sub_nonneg.mpr ha.2.le,sub_le_sub_right hb.2.le a⟩
  have heq := ((profile_controls P hs (b-a)).unique (p := ()) hν hd.1
    (restrict_solution h hd.2) h₀).2.2
  refine ⟨e₀,y,hy,z,W,u,h,(heq (left_mem_Icc.mpr hd.1)).trans hstart,?_⟩
  have hu : (u (b-a)).val 0 = v.val := by rw [heq (right_mem_Icc.mpr hd.1),hend]
  have hoff (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) : a+t ∉ Ioo a b :=
    fun hc => by linarith [ht.1,hc.2]
  have hn (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) : wallLoad P.normal a α t = 0 :=
    wall_off hs () _ (hoff t ht)
  have hp (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) : wallLoad P.scalar a α t = 0 :=
    wall_off hs () _ (hoff t ht)
  have hj (t : ℝ) (ht : t ∈ Icc (b-a) (T-a)) :
      ((fun r => F (a+r)) + volumeLoad P.body a α) t = F (b+(t-(b-a))) := by
    rw [Pi.add_apply,volume_off hs () _ (hoff t ht),add_zero,show b+(t-(b-a)) = a+t by ring]
  have ht := free_tail (J := fun r => F (b+r)) h hd hj hn hp
  rw [sub_sub_sub_cancel_right] at ht
  let q := reconstruction dom.curl_bijective (z (b-a))
  have hq : val Ω q = v.val := by
    have hg := zero_recover (h.normal (b-a) hd) (h.curl (b-a) hd)
      (fun r _ => congrFun (hn _ (left_mem_Icc.mpr hd.2)) r)
    rw [hg] at hu
    exact hu
  have hm : ∃ e' : EnergyVelocity Ω ν (T-b) (val Ω q) (fun r => F (b+r)),
      e'.U (T-b) = e.U (T-b) := by
    rw [hq]
    exact ⟨e,rfl⟩
  obtain ⟨e',he'⟩ := hm
  have hc : curl Ω q = z (b-a) := curl_reconstruction _ _
  rw [← hc] at ht
  have hv := tail_identity c hν (sub_pos.mpr hb.2) (shift hf hb.1.le le_rfl) q ht e'
  rw [show b-a+(T-b) = T-a by ring,he'] at hv
  exact hv

end SingleControl.InteriorBridge
