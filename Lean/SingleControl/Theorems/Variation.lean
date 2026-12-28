module
public import SingleControl.Theorems.Reflection
public import SingleControl.HeightTopologyIndependent
public import SingleControl.EndpointRankFinal

/-! # Local endpoint variation from the two selection properties alone

A single nonzero response rules out the zero vorticity trace. No overlap
hypothesis is needed for the analytic variation argument once (iii) is given.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.EndpointRank
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {a T ν : ℝ} {F : ℝ → H Ω} {x : H Ω}
  {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {m : ℕ}

theorem of_response (dom : Domain Ω Γ) (h : Reflection.FromRest dom p φ) :
    ∃ s, φ s ≠ 0 := by
  refine Function.ne_iff.mp ?_
  intro he
  subst φ
  obtain ⟨ν,T,hν,hT,α,u,ha,hc,hw,_,hi,hn⟩ := h
  have hz := (HeightTopology.zero_trace dom u hν
    ⟨ha,hc,by rw [sub_self]; exact hw⟩ hi).2 hT.le
  exact hn (by rw [hz, inner_zero_left])

theorem families_of_uniform (h : Uniform p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    WallFamilies p φ ν a T x F := by
  have hf' : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  let f : Reset.Drive Ω T := hf'.toLp F
  have hF : ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F := by
    rw [restrict_Ioo_eq_restrict_Icc]
    exact hf'.coeFn_toLp
  intro V hV δ hδ
  let W := insert (0 : X Ω) V
  let j : C(V,W) := ⟨fun v => ⟨v.val,mem_insert_of_mem _ v.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  obtain ⟨α,hα,γ,hγ,hu⟩ := h ν T a δ 1 hν ha.le hat hδ zero_lt_one
    (‖x‖+1) (by positivity) W (insert_nonempty _ _) (hV.insert _)
    {f} (singleton_nonempty _) isCompact_singleton
  refine ⟨fun v => α (j v),hα.comp j,fun v => ?_⟩
  obtain ⟨y,hy,hclose⟩ := hu x hx (le_add_of_nonneg_right zero_le_one) f
    (mem_singleton f) F hF (j v)
  exact ⟨y,hy,hclose.trans_lt hγ⟩

/-- Corollary 12.4 for a profile satisfying the revised assertion (iii). -/
theorem corollary_12_4 (dom : Domain Ω Γ) (h : Inlet.Trace c φ)
    (hiii : Theorems.Steering p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : Function.Surjective L) :
    Variation (wallEnd p φ ν a T x F) L := by
  have hn := of_response dom (hiii.2.from_rest dom)
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩
  have hx' := (Interior.orthogonal_iff d x).mp hx
  have hs := wall_steering ha (families_of_uniform hiii.1 hν ha hat hx' hf)
  have hf' : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  obtain ⟨P,hP,hv⟩ := wall_analytic dom p h hn hν ha hat hx' hf'
  exact variation hs (fun _ _ _ hy hv' => Wall.Ends.unique hy hv' dom hν (ha.trans hat).le hf)
    hP hv L hL

end SingleControl.Theorems
