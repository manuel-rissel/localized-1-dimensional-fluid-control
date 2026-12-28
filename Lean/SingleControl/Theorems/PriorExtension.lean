module
public import SingleControl.Theorems.PriorExtensionShort
public import SingleControl.LocalTracesNonzero

/-! # Interior rearrangements and averaging after arbitrary earlier signals

One scalar control works for the compact family. Earlier signals need only
be jointly continuous in value, smooth and compactly supported individually,
and zero on the prescribed common free interval.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Wall SingleControl.Reset SingleControl.TransportBridge
open SingleControl.ClearanceBridge.Vary.Common

variable {Ω Γ : Set Plane} {ν T a d η ε : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {dom : Domain Ω Γ} {K : Type} [TopologicalSpace K]
  [CompactSpace K] [T2Space K] {B : K → ℝ → ℝ}

/-- Every allowed Hamiltonian pullback is realized at the exact end of the
free interval, with one mean-zero coefficient for all preceding controls. -/
theorem point_pullback (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ)
    {g : Plane → Plane} (hg : Hamilton.Allowed Ω g)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Grid.pull (hg.area dom) (V k)‖ < ε := by
  obtain ⟨Y,hY,hl⟩ := hs.local_traces
  have h : Short dom c Y φ (Grid.pull (hg.area dom)) 0 :=
    of_quick ((GeneralTrace.elementary hY hφ hs.nonzero hl).allowed hg)
  obtain ⟨β,hβ,hc⟩ := point_viscosity_short h hY hφ hs.nonzero hν ha ht (half_pos hη) he X F hB
  exact ⟨β,hβ.balanced hη,hc⟩

/-- Inverse-map form of the interior rearrangements lemma. -/
theorem hamlemma (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ)
    {π₀ : Plane → Plane} (hp : Hamilton.Allowed Ω π₀)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ g, Function.LeftInverse g π₀ ∧ Function.RightInverse g π₀ ∧
      ∃ β, Admissible T a η β ∧ ∃ V Z W : C(K,Scalar Ω),
        Response dom p φ ν T X F B V ∧
        Response dom p φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] fun x => V k (g x)) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨g,hg,hl,hr⟩ := hp.inverse
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := point_pullback hs hφ hg hν ha ht hη he X F hB
  let W : C(K,Scalar Ω) := ⟨fun k => Grid.pull (hg.area dom) (V k),
    (Grid.pull (hg.area dom)).continuous.comp V.continuous⟩
  exact ⟨g,hl,hr,β,hβ,V,Z,W,hV,hZ,
    fun k => ⟨Lp.coeFn_compMeasurePreserving (V k) (hg.area dom),hc k⟩⟩

local notation "μ" => volume.restrict Ω
variable {M : Scalar Ω →L[ℝ] Scalar Ω} {q : Plane → Plane → ℝ}
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {V : C(K,Scalar Ω)}

/-- Approximation relative to a fixed physical response without the added signal. -/
theorem point_average_at (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (hB : PriorFamily T a B) (hV : Response dom p φ ν T X F B V) :
    ∃ β, Admissible T a η β ∧ ∃ Z : C(K,Scalar Ω),
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε := by
  obtain ⟨g,hg,hg'⟩ := average_motion dom hq hM V (half_pos he)
  obtain ⟨ρ,hρ,hr⟩ := velocity_tolerance dom (half_pos he)
  obtain ⟨β,hβ,V',Z,hV',hZ,hc⟩ := point_pullback hs hφ hg hν ha ht hη hρ X F hB
  have hv := hV'.unique hV hν (ha.trans_lt ht)
  subst V'
  refine ⟨β,hβ,Z,hZ,?_⟩
  intro k
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hr _ _ (hc k)) (hg' k)).trans_eq (add_halves ε))

/-- Instantaneous approximation in velocity, uniformly over the data and
prior signals with one common mean-zero coefficient. -/
theorem averaging (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε := by
  obtain ⟨_,_,V,_,hV,_⟩ := point_pullback hs hφ .identity hν ha ht hη he X F hB
  obtain ⟨β,hβ,Z,hZ,hc⟩ := point_average_at hs hφ hq hM hν ha ht hη he hB hV
  exact ⟨β,hβ,V,Z,hV,hZ,hc⟩

/-- The same coefficient attains the H error now and the V error after
any specified positive free delay with a compact family of body forces. -/
theorem averaging_delay (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B)
    (hd : 0 < d) (G : C(K,Drive Ω d)) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε ∧
        Delayed dom ν d ε (G k) (recover dom (Z k)) (recover dom (M (V k))) := by
  obtain ⟨_,_,V,_,hV,_⟩ := point_pullback hs hφ .identity hν ha ht hη he X F hB
  let W : C(K,Solenoidal Ω) := ⟨fun k => recover dom (M (V k)),
    (recover dom).continuous.comp (M.continuous.comp V.continuous)⟩
  obtain ⟨δ,hδ,hu⟩ := delay_tolerance dom hν hd he W G
  obtain ⟨β,hβ,Z,hZ,hc⟩ := point_average_at hs hφ hq hM hν ha ht hη (lt_min he hδ) hB hV
  refine ⟨β,hβ,V,Z,hV,hZ,?_⟩
  intro k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hc k)
  exact ⟨h₁,hu k _ h₂⟩

/-- The kernel alone supplies the contraction and the approximating coefficient. -/
theorem averaging_kernel (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hq : Grid.Kernel μ q)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ M : Scalar Ω →L[ℝ] Scalar Ω, ‖M‖ ≤ 1 ∧
      (∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ) ∧
      ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
        Response dom p φ ν T X F B V ∧
        Response dom p φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε := by
  obtain ⟨M,hn,hM,_⟩ := Hamilton.averaging dom hq
  exact ⟨M,hn,hM,averaging hs hφ hq hM hν ha ht hη he X F hB⟩

/-- One coefficient achieves the immediate and delayed conclusions for the
operator obtained directly from the kernel. -/
theorem averaging_kernel_delay (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hq : Grid.Kernel μ q)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B)
    (hd : 0 < d) (G : C(K,Drive Ω d)) :
    ∃ M : Scalar Ω →L[ℝ] Scalar Ω, ‖M‖ ≤ 1 ∧
      (∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ) ∧
      ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
        Response dom p φ ν T X F B V ∧
        Response dom p φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε ∧
          Delayed dom ν d ε (G k) (recover dom (Z k)) (recover dom (M (V k))) := by
  obtain ⟨M,hn,hM,_⟩ := Hamilton.averaging dom hq
  exact ⟨M,hn,hM,averaging_delay hs hφ hq hM hν ha ht hη he X F hB hd G⟩

end SingleControl.Theorems
