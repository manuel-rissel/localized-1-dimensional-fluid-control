module
public import SingleControl.TransportBridgeScale

/-! # Interior rearrangements at a prescribed physical time -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}

variable {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {V Z : C(K,Scalar Ω)}

omit [CompactSpace K] [T2Space K] in
theorem Response.unique (hV : Response dom p φ ν T X F B V)
    (hZ : Response dom p φ ν T X F B Z) (hν : 0 < ν) (hT : 0 < T) : V = Z := by
  apply ContinuousMap.ext
  intro k
  have hf := (Lp.memLp (F k)).mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
  have he := (hV k _ EventuallyEq.rfl).unique (hZ k _ EventuallyEq.rfl) dom hν hT.le hf
  exact (reconstruction dom.curl_bijective).injective he

omit [CompactSpace K] [T2Space K] in
theorem Response.physical_vorticity (hV : Response dom p φ ν T X F B V)
    (hν : 0 < ν) (hT : 0 < T) (k : K) {G : ℝ → H Ω} (hg : ⇑(F k) =ᵐ[time T] G) :
    (∃ m : Motion p φ ν T G (B k), m.U 0 = (X k).val) ∧
    ∀ m : Motion p φ ν T G (B k), m.U 0 = (X k).val → m.vort T = V k := by
  have h := hV k G hg
  constructor
  · obtain ⟨m,hm,_⟩ := h
    exact ⟨m,hm⟩
  intro m hm
  have hf := ((Lp.memLp (F k)).ae_eq hg).mono_measure
    (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
  rw [terminal_unique dom hν hT hf h m hm,curl_reconstruction]

/-- Every allowed Hamiltonian pullback is realized at the exact end of the
free interval, with one mean-zero coefficient for all preceding controls. -/
theorem pullback (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    {g : Plane → Plane} (hg : Hamilton.Allowed Ω g)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Grid.pull (hg.area dom) (V k)‖ < ε := by
  obtain ⟨Y,hY,hl⟩ := hs.local_traces
  have h : Short dom c Y φ (Grid.pull (hg.area dom)) 0 :=
    of_quick ((GeneralTrace.elementary hY hφ hne hl).allowed hg)
  obtain ⟨β,hβ,hc⟩ := h.viscosity hY hφ hne hν ha ht (half_pos hη) he X F hB
  exact ⟨β,hβ.balanced hη,hc⟩

/-- Inverse-map form of the interior rearrangements lemma. -/
theorem hamlemma (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    {π₀ : Plane → Plane} (hp : Hamilton.Allowed Ω π₀)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ g, Function.LeftInverse g π₀ ∧ Function.RightInverse g π₀ ∧
      ∃ β, Admissible T a η β ∧ ∃ V Z W : C(K,Scalar Ω),
        Response dom p φ ν T X F B V ∧
        Response dom p φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] fun x => V k (g x)) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨g,hg,hl,hr⟩ := hp.inverse
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := pullback hs hφ hne hg hν ha ht hη he X F hB
  let W : C(K,Scalar Ω) := ⟨fun k => Grid.pull (hg.area dom) (V k),
    (Grid.pull (hg.area dom)).continuous.comp V.continuous⟩
  exact ⟨g,hl,hr,β,hβ,V,Z,W,hV,hZ,
    fun k => ⟨Lp.coeFn_compMeasurePreserving (V k) (hg.area dom),hc k⟩⟩

end SingleControl.TransportBridge
