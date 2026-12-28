module
public import SingleControl.EndpointRankInterior
public import SingleControl.EndpointRankBoundary
public import SingleControl.MotionUnique
public import SingleControl.Reflection

/-! # Local variation of terminal values

The interior assertion is `interior_variation`. For boundary data the
manuscript assumes Theorem 7.1 (iii), represented by `Reflection.Steering`.
Only the uniform approximation part of that assertion is used here.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {a T ν : ℝ} {F : ℝ → H Ω} {x : H Ω}
  {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {m : ℕ}

/-- Apply the simultaneous clause to one force class and a ball containing
the chosen initial state. Adjoining zero allows the target set to be empty. -/
theorem families_of_iii (h : Reflection.Steering p φ)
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
  obtain ⟨α,hα,γ,hγ,hu⟩ := h.2 ν T a δ 1 hν ha.le hat hδ zero_lt_one
    (‖x‖+1) (by positivity) W (insert_nonempty _ _) (hV.insert _)
    {f} (singleton_nonempty _) isCompact_singleton
  refine ⟨fun v => α (j v),hα.comp j,fun v => ?_⟩
  obtain ⟨y,hy,hclose⟩ := hu x hx (le_add_of_nonneg_right zero_le_one) f
    (mem_singleton f) F hF (j v)
  exact ⟨y,hy,hclose.trans_lt hγ⟩

/-- The boundary case of the corollary, with precisely the profile condition
of Theorem 7.1 (iii) under its standing overlap hypothesis. -/
theorem wall_variation (dom : Domain Ω Γ) (h : Inlet.Trace c φ)
    (ho : Inlet.Overlap p φ) (hiii : Reflection.Steering p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : Function.Surjective L) :
    Variation (wallEnd p φ ν a T x F) L := by
  obtain ⟨z,_,hz⟩ := ho
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩
  have hx' := (Interior.orthogonal_iff d x).mp hx
  have hs := wall_steering ha (families_of_iii hiii hν ha hat hx' hf)
  have hf' : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  obtain ⟨P,hP,hv⟩ := wall_analytic dom p h ⟨z,left_ne_zero_of_mul hz⟩ hν ha hat hx' hf'
  exact variation hs (fun _ _ _ hy hv' => Wall.Ends.unique hy hv' dom hν (ha.trans hat).le hf)
    hP hv L hL

/-- The explicit inlet profile needs no Steering assumption. -/
theorem standard_variation (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : Function.Surjective L) :
    Variation (wallEnd p p.u ν a T x F) L :=
  wall_variation dom (Inlet.inlet_trace p) (Inlet.standard_overlap p)
    (Reflection.standard_steering dom p) hν ha hat hx hf L hL

end SingleControl.EndpointRank
