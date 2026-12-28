module
public import SingleControl.DriftCompareMultipliers
public import SingleControl.DriftCompareCoercive

/-! # The homogeneous Dirichlet problem with a prescribed solenoidal drift -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Wall.Kinetic EndpointRank
variable {U : ℝ → H1 Ω} {F J : ℝ → H Ω}

private theorem time_product {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (M : X →L[ℝ] Y →L[ℝ] Y)
    {u : ℝ → X} (h : MemLp u ⊤ τ) :
    ∃ L : Lp Y 2 τ →L[ℝ] Lp Y 2 τ, ∀ V, ⇑(L V) =ᵐ[τ] fun t => M (u t) (V t) := by
  refine ⟨M.holderL τ ⊤ 2 2 (h.toLp u),?_⟩
  intro V
  filter_upwards [M.coeFn_holder (r := 2) (h.toLp u) V,h.coeFn_toLp] with t ht he
  exact ht.trans (by rw [he])

theorem lift_gradient (dom : Domain Ω Γ) (h : MemLp U ⊤ τ) (hd : ∀ᵐ t ∂τ, (U t).val 0 = D t) :
    ∃ K : Flux Ω T →L[ℝ] Flux Ω T, ∀ V : Flux Ω T, ∀ᵐ t ∂τ, ∀ u : Scalar Ω,
      DirichletGraph u (V t) → Product u (D t) (K V t) := by
  obtain ⟨M,hM⟩ := first_order dom
  obtain ⟨L,hL⟩ := time_product M h
  refine ⟨L,?_⟩
  intro V
  filter_upwards [hL V,hd] with t ht hv
  intro v hg
  rw [ht,← hv]
  exact hM _ hg

theorem cancel {u B : H Ω} (hu : Sol u) (hz : DirichletGraph z G)
    (hb : Product z u B) {K : H Ω →L[ℝ] H Ω} (hK : Represents K u) : ⟪G,B⟫_ℝ = 0 := by
  have he : B = K G := Lp.ext (hb.trans (hK hz).symm)
  rw [he,hK.cancel hu hz]

theorem Admissible.cancellation (dom : Domain Ω Γ) (h : Admissible T D) :
    ∀ᵐ t ∂τ, ∀ (u : Scalar Ω) (P B : H Ω), DirichletGraph u P → Product u (D t) B →
      ⟪P,B⟫_ℝ = 0 := by
  rcases h.regular with ⟨U,_,hD⟩ | ⟨U,_,hD⟩
  · obtain ⟨M,hM⟩ := first_order dom
    filter_upwards [hD,h.sol] with t ht hs
    intro u P B hu hb
    exact cancel hs hu hb (K := M (U t)) (by rw [← ht]; exact hM _)
  · filter_upwards [hD,h.sol] with t ht hs
    intro u P B hu hb
    have hm : DriftMultiplier (bounded Ω (U t)) := ⟨D t,bounded_product ht,hs⟩
    have he : B = bounded Ω (U t) u := Lp.ext (hb.trans (bounded_product ht u).symm)
    rw [he,hm.cancel hu]

private theorem lower_gradient {F : Flux Ω T} {s : State Ω T} (h : Heat ν 0 F s)
    (ht : 0 < T) : ν * ‖s.2‖^2 ≤ ⟪s.2,F⟫_ℝ := by
  have he := h.energy ht
  rw [norm_zero,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  nlinarith only [he,sq_nonneg ‖s.1 ⟨T,right_mem_Icc.mpr ht.le⟩‖]

private theorem solve_heat (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    {K : Flux Ω T →L[ℝ] Flux Ω T}
    (hc : ∀ (J : Flux Ω T) (s : State Ω T), Heat ν 0 J s → ⟪s.2,K s.2⟫_ℝ = 0)
    (B : Flux Ω T) (x : Scalar Ω) :
    ∃ L : Flux Ω T, ∃ s : State Ω T, Heat ν x L s ∧ L - B = K s.2 := by
  obtain ⟨S,hS⟩ := heat_solver dom hν hT
  let A := (ContinuousLinearMap.snd ℝ (Curl Ω T) (Flux Ω T)).comp S
  obtain ⟨p⟩ := dom.heat hν hT x (0 : ℝ → H Ω) MemLp.zero
  have hi : Heat ν x (0 : Flux Ω T) (readHeat p) := read_heat p (Lp.coeFn_zero _ _ _)
  obtain ⟨L,hL⟩ := solve_transport (A := A) (K := K) hν (fun J => lower_gradient (hS J) hT)
    (fun J => hc J _ (hS J)) (B + K (readHeat p).2)
  refine ⟨L,S L + readHeat p,?_,?_⟩
  · simpa using (hS L).add hi
  change L - B = K (A L + (readHeat p).2)
  rw [map_add]
  rw [sub_eq_iff_eq_add] at hL ⊢
  exact hL.trans (by rw [add_comm _ (K (A L)),add_comm B,← add_assoc])

private theorem solve_first (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (h : Admissible T D) (hU : MemLp U ⊤ τ) (hd : ∀ᵐ t ∂τ, (U t).val 0 = D t)
    (hf : MemLp F 2 τ) (x : Scalar Ω) :
    ∃ L : Flux Ω T, ∃ s : State Ω T, Heat ν x L s ∧
      ∀ᵐ t ∂τ, ∀ ht : t ∈ Icc (0:ℝ) T, Product (s.1 ⟨t,ht⟩) (D t) (L t - F t) := by
  obtain ⟨K,hK⟩ := lift_gradient dom hU hd
  have hc (J : Flux Ω T) (s : State Ω T) (hs : Heat ν 0 J s) : ⟪s.2,K s.2⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [h.cancellation dom,hs.gradient,ae_restrict_mem measurableSet_Icc,hK s.2]
      with t ht hg ht' hk
    exact ht _ _ _ (hg ht') (hk _ (hg ht'))
  obtain ⟨L,s,hp,he⟩ := solve_heat dom hν hT hc (hf.toLp F) x
  refine ⟨L,s,hp,?_⟩
  filter_upwards [hp.gradient,hK s.2,Lp.coeFn_sub L (hf.toLp F),hf.coeFn_toLp]
    with t hg hk h₁ h₂
  intro ht
  have ht' := hk _ (hg ht)
  rw [← he,h₁,Pi.sub_apply,h₂] at ht'
  exact ht'

theorem heat_with_drift (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (h : Admissible T D) (hf : MemLp F 2 τ) (x : Scalar Ω) :
    ∃ J : ℝ → H Ω, MemLp J 2 τ ∧ ∃ p : HeatPath ν T x J,
      ∀ᵐ t ∂τ, Product (p.z t) (D t) (J t - F t) := by
  rcases h.regular with ⟨U,hU,hd⟩ | ⟨U,hU,hd⟩
  · obtain ⟨L,_,⟨p,rfl⟩,he⟩ := solve_first dom hν hT h hU hd hf x
    refine ⟨L,Lp.memLp _,p,?_⟩
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht he' using ht he'
  · obtain ⟨J,hJ,p,hp⟩ := dom.drift_heat hν hT F hf _ ((bounded Ω).comp_memLp' hU) x
    refine ⟨J,hJ,p,?_⟩
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with t ht he
    rw [hp t he,add_sub_cancel_right]
    exact bounded_product ht _

end SingleControl.DriftCompare
