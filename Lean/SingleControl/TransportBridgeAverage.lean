module
public import SingleControl.TransportBridgeHamilton
public import SingleControl.TransportBridgeDelay
public import SingleControl.Hamiltonian

/-! # Averaging with the physical one-profile coefficient -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}


local notation "μ" => volume.restrict Ω
variable {M : Scalar Ω →L[ℝ] Scalar Ω} {q : Plane → Plane → ℝ}
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {V : C(K,Scalar Ω)}

omit [T2Space K] in
/-- Compact approximation of the prescribed integral operator by a
Hamiltonian pullback, expressed in the solenoidal velocity norm. -/
theorem average_motion (dom : Domain Ω Γ) (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (V : C(K,Scalar Ω)) (he : 0 < ε) :
    ∃ g, ∃ hg : Hamilton.Allowed Ω g, ∀ k,
      ‖recover dom (Grid.pull (hg.area dom) (V k)) - recover dom (M (V k))‖ < ε := by
  obtain ⟨R,_,hR,h⟩ := Hamilton.averaging dom hq
  obtain ⟨_,_,g,hg,_,_,hm,hc⟩ := h _ (isCompact_range V.continuous) _ he
  refine ⟨g,hg,?_⟩
  intro k
  have hmk : M (V k) = R (V k) := Lp.ext ((hM _).trans (hR _).symm)
  rw [Injection.recover_dist,hmk]
  exact hc _ (mem_range_self k)

theorem average_at (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (hB : Prior T a B) (hV : Response dom p φ ν T X F B V) :
    ∃ β, Admissible T a η β ∧ ∃ Z : C(K,Scalar Ω),
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε := by
  obtain ⟨g,hg,hg'⟩ := average_motion dom hq hM V (half_pos he)
  obtain ⟨ρ,hρ,hr⟩ := velocity_tolerance dom (half_pos he)
  obtain ⟨β,hβ,V',Z,hV',hZ,hc⟩ := pullback hs hφ hne hg hν ha ht hη hρ X F hB
  have hv := hV'.unique hV hν (ha.trans_lt ht)
  subst V'
  refine ⟨β,hβ,Z,hZ,?_⟩
  intro k
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hr _ _ (hc k)) (hg' k)).trans_eq (add_halves ε))

/-- Instantaneous approximation in velocity, uniformly over the data and
prior signals with one common mean-zero coefficient. -/
theorem averaging (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε := by
  obtain ⟨_,_,V,_,hV,_⟩ := pullback hs hφ hne .identity hν ha ht hη he X F hB
  obtain ⟨β,hβ,Z,hZ,hc⟩ := average_at hs hφ hne hq hM hν ha ht hη he hB hV
  exact ⟨β,hβ,V,Z,hV,hZ,hc⟩

/-- The same coefficient attains the H error now and the V error after
any specified positive free delay with a compact family of body forces. -/
theorem averaging_delay (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B)
    (hd : 0 < d) (G : C(K,Drive Ω d)) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε ∧
        Delayed dom ν d ε (G k) (recover dom (Z k)) (recover dom (M (V k))) := by
  obtain ⟨_,_,V,_,hV,_⟩ := pullback hs hφ hne .identity hν ha ht hη he X F hB
  let W : C(K,Solenoidal Ω) := ⟨fun k => recover dom (M (V k)),
    (recover dom).continuous.comp (M.continuous.comp V.continuous)⟩
  obtain ⟨δ,hδ,hu⟩ := delay_tolerance dom hν hd he W G
  obtain ⟨β,hβ,Z,hZ,hc⟩ := average_at hs hφ hne hq hM hν ha ht hη (lt_min he hδ) hB hV
  refine ⟨β,hβ,V,Z,hV,hZ,?_⟩
  intro k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hc k)
  exact ⟨h₁,hu k _ h₂⟩

end SingleControl.TransportBridge
