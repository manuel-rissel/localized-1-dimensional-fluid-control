module
public import SingleControl.ConeHeatRestrict

/-! # Earlier free evolution converts arbitrary energy data to regular starting velocities -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Cone.Rough
open SingleControl.Reset (Drive Gap)
set_option maxHeartbeats 750000
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {h : Domain Ω Γ} {Y : H Ω} {T a d η ε b : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L] {A : L → ℝ → ℝ}
  {I J : Set ℝ}

variable {z q : Scalar Ω} {x : Solenoidal Ω} {f : Drive Ω T} {f' : Drive Ω d}
  {g : Signals c T} {g' : Signals c d}


theorem shift_read (hY : ProfileLift p Y) (ha : 0 < a) (he : a+d = T)
    (hα : Continuous α) (hz : ∀ t ∈ Icc 0 a, α t = 0) (hg : ∀ᵐ t ∂time a, g t = 0)
    (hf : ⇑f' =ᵐ[time d] fun t => f (a+t))
    (hg' : ⇑g' =ᵐ[time d] fun t => g (a+t))
    (hd : 0 ≤ d) (hq : Gap 1 a f x q)
    (hr : JointWall.Reads h Y x f α g z) :
    JointWall.Reads h Y (start (reconstruction h.curl_bijective q)) f' (advance a α) g' z := by
  have hat : a ≤ T := (le_add_of_nonneg_right hd).trans_eq he
  obtain ⟨K,l,v,U,hu,he'⟩ := hr
  have h₀ : ∀ᵐ t ∂time a, α t • Y = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hz _ ht,zero_smul]
  have h₁ : ∀ᵐ t ∂time a, wallSignal h c T g t = 0 := by
    filter_upwards [hg,ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hat)
      (wallSignal_ae h g)] with t ht hv
    rw [hv,ht,map_zero]
  obtain ⟨u,hu',_⟩ := hu.free_prefix ha.le hat h₀ h₁
  have he₀ := (hu.smoothing h one_pos le_rfl ha.le hat h₀ h₁).1 a (right_mem_Ioc.mpr ha)
  have hq' : Gap 1 a f x (curl Ω (strongValue Ω (U a))) :=
    ⟨u,_,by rw [hu']; exact he₀,rfl⟩
  have hi : val Ω (reconstruction h.curl_bijective q) = U a := by
    rw [hq.unique hq' h one_pos ha ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right hat))),reconstruction_curl]
    exact he₀
  have hc : Continuous (advance a α) := hα.comp (continuous_const.add continuous_id)
  obtain ⟨_,_,hb⟩ := hY.velocity h hc d
  refine (hu.shift h.isOpen ha.le he.le hb .rfl hf (shift_arc h ha.le he.le hg')).elim ?_
  intro v' hv
  exact ⟨K,l,v',_,hi.symm ▸ hv.2,(congrArg U he).trans he'⟩

theorem advance_trace (ha : 0 ≤ a) (he : a+d ≤ T) (hg : JointTrace c φ α g)
    (hg' : ⇑g' =ᵐ[time d] fun t => g (a+t)) : JointTrace c φ (advance a α) g' := by
  filter_upwards [shift_ae ha he hg,hg'] with t ht he'
  rw [he']
  exact ht

theorem prefix_joint (ha : a ≤ T) (hg : JointTrace c φ α g)
    (hz : ∀ t ∈ Icc 0 a, α t = 0) : ∀ᵐ t ∂time a, g t = 0 := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ha) hg.zero,
    ae_restrict_mem measurableSet_Icc] with t ht hm using ht (hz t hm)

theorem initial_family (h : Domain Ω Γ) (ha : 0 < a) (hat : a ≤ T)
    (X₀ : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ Z : C(K,Scalar Ω), ∀ k, Gap 1 a (F k) (X₀ k) (Z k) := by
  obtain ⟨Z,hZ⟩ := Reset.initial_continuous h one_pos ha hat
  exact ⟨⟨fun k => Z (X₀ k,F k),Z.continuous.comp (X₀.continuous.prodMk F.continuous)⟩,
    fun k => hZ (X₀ k,F k)⟩

end SingleControl.Cone.Passive
