module
public import SingleControl.LocalTracesNonzeroCore
public import SingleControl.TransportBridgeAverage
public import SingleControl.TransportBridgeData

/-! # Rearrangement and simultaneous approximation under local saturation

The nonvanishing needed by the physical evolution follows from the availability
of a single trace on the saturation patch. No overlap assumption is used.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection.LocalSaturation
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Wall SingleControl.Reset SingleControl.TransportBridge
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {φ : ℝ → ℝ} {ν T a b d η ε : ℝ}

/-- A locally saturating profile has a nonzero vorticity component. -/
theorem nonzero (hs : LocalSaturation dom p φ) : ∃ z, φ z ≠ 0 := by
  obtain ⟨Y, hY, hl⟩ := hs.local_traces
  exact hl.nonzero hY

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ}

/-- Rearrangement by an arbitrary finite composition of Hamiltonian flows. -/
theorem hamlemma (hs : LocalSaturation dom p φ) (hφ : Inlet.Trace c φ)
    {π₀ : Plane → Plane} (hp : Hamilton.Allowed Ω π₀)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ g, Function.LeftInverse g π₀ ∧ Function.RightInverse g π₀ ∧
      ∃ β, Admissible T a η β ∧ ∃ V Z W : C(K,Scalar Ω),
        Response dom p φ ν T X F B V ∧
        Response dom p φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] fun x => V k (g x)) ∧ ‖Z k - W k‖ < ε :=
  TransportBridge.hamlemma hs hφ hs.nonzero hp hν ha ht hη he X F hB

local notation "μ" => volume.restrict Ω
variable {M : Scalar Ω →L[ℝ] Scalar Ω} {q : Plane → Plane → ℝ}

/-- Approximation of a prescribed average in velocity. -/
theorem averaging (hs : LocalSaturation dom p φ) (hφ : Inlet.Trace c φ)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε :=
  TransportBridge.averaging hs hφ hs.nonzero hq hM hν ha ht hη he X F hB

/-- The averaged endpoint may be followed by a fixed positive free delay. -/
theorem averaging_delay (hs : LocalSaturation dom p φ) (hφ : Inlet.Trace c φ)
    (hq : Grid.Kernel μ q)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, q x y * u y ∂μ)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B)
    (hd : 0 < d) (G : C(K,Drive Ω d)) :
    ∃ β, Admissible T a η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖recover dom (Z k) - recover dom (M (V k))‖ < ε ∧
        Delayed dom ν d ε (G k) (recover dom (Z k)) (recover dom (M (V k))) :=
  TransportBridge.averaging_delay hs hφ hs.nonzero hq hM hν ha ht hη he X F hB hd G

variable {D : Set (Data Ω T)}

/-- Uniform removal of the initial vorticity. -/
theorem reset (hs : LocalSaturation dom p φ) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hη : 0 < η) (he : 0 < ε)
    (hD : IsCompact D) :
    ∃ α, Admissible T b η α ∧ ∃ γ < ε,
      ∀ d ∈ D, ∀ F : ℝ → H Ω, ⇑d.2 =ᵐ[volume.restrict (Ioo 0 T)] F →
      (∃ m : Motion p φ ν T F α, m.U 0 = d.1.val) ∧
      ∀ m : Motion p φ ν T F α, m.U 0 = d.1.val → ‖m.vort T‖ ≤ γ :=
  TransportBridge.reset hs hφ hs.nonzero hν hb ht hη he hD

/-- Simultaneous approximation for compact sets of data and curl targets. -/
theorem open_full (hs : LocalSaturation dom p φ) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hη : 0 < η) (he : 0 < ε)
    (hD : IsCompact D) {W : Set (Scalar Ω)} (hW : IsCompact W) :
    ∃ A : W → ℝ → ℝ, Family W T b η A ∧ ∃ γ < ε,
      ∀ d ∈ D, ∀ F : ℝ → H Ω, ⇑d.2 =ᵐ[volume.restrict (Ioo 0 T)] F →
        ∃ U : C(W,X Ω), ∀ w : W,
          Ends p φ ν T d.1.val F (A w) (U w) ∧
          ‖U w - reconstruction dom.curl_bijective w.val‖ ≤ γ :=
  TransportBridge.open_full hs hφ hs.nonzero hν hb ht hη he hD hW

end SingleControl.Reflection.LocalSaturation
