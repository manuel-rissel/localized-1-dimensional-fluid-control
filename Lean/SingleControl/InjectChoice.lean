module
public import SingleControl.InjectEndpoint
public import SingleControl.InjectMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common kernel for the physical heat columns -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {a : Fin (n+1) → ℝ → ℝ} {ρ : Plane → ℝ} {Q : Mat (n+1)}

/-- The two pieces needed from small-time heat asymptotics. The raw
probes are even powers with no centering, cutoff or rescaling of rows. -/
def MomentLimit (Ω : Set Plane) (ψ ρ : Plane → ℝ) (a : Fin (n+1) → ℝ → ℝ)
    (Q : Mat (n+1)) : Prop :=
  ∀ q : ℝ → Fin (n+1) → Scalar Ω, (∀ᶠ r : ℝ in 𝓝[>] 0, Packets Ω ψ a r (q r)) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      MomentBound (volume.restrict Ω) B (fun x => ρ x/r) (columns (q r))) ∧
    Tendsto (fun r => pairing (volume.restrict Ω) (raw n (fun x => ρ x/r)) (columns (q r)))
      (𝓝[>] 0) (𝓝 Q)

theorem physical_selector (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hs : ∀ j, tsupport (a j) ⊆ Ioo 0 1)
    (hw : Centered μ A w) (hw' : Tests w M) (hM : 0 ≤ M)
    (hρ : Measurable ρ) (hQ : Q.det ≠ 0) (hl : MomentLimit Ω ψ ρ a Q) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ q, Packets Ω ψ a r q ∧
        Selector μ A C w (centeredRows μ A δ (trim n R (fun x => ρ x/r))) (columns q) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨q,hq⟩ := physical_packets dom hψ ha hs
  obtain ⟨⟨B,hB,hb⟩,ht⟩ := hl q hq
  obtain ⟨R,hR,δ,hd,C,hC,h⟩ := cutoff_selector hw hw' hM
    (fun r => hρ.div_const r) hB hb hQ ht
  refine ⟨R,hR,δ,hd,C,hC,?_⟩
  filter_upwards [hq,h] with r hp h'
  exact ⟨_,hp,h'⟩

/-- A common heat packet family and selector are fixed before the
coefficient-dependent wall amplitudes. -/
structure Choice (dom : Domain Ω Γ) (ψ : Plane → ℝ) (a : Fin (n+1) → ℝ → ℝ)
    (D : Set (Reset.Drive Ω d)) (w h : Fin (n+1) → Plane → ℝ)
    (A B C R ε r : ℝ) (q : Fin (n+1) → Scalar Ω) : Prop where
  pos : 0 < r
  duration : r^2 < d
  heat : Packets Ω ψ a r q
  selector : Selector (volume.restrict Ω) A C w h (columns q)
  primitive : ∀ v : Fin (n+1) → ℝ, ‖v‖ ≤ R → ∀ t ∈ Icc 0 (r^2),
    |∫ s in (0:ℝ)..t, signal r (train a (command Ω A h q v)) s| ≤ B*r
  endpoint : ∀ v : Fin (n+1) → ℝ, ‖v‖ ≤ R →
    ∀ {x : Scalar Ω}, ‖x‖ ≤ min 1 (ε/2) → ∀ F ∈ D,
    ∃ z, Realized dom ψ a d r (command Ω A h q v) x F z ∧
      ‖z (r^2)-weighted q (command Ω A h q v)‖ < ε

theorem choose_injection (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hs : ∀ j, tsupport (a j) ⊆ Ioo 0 1)
    (hw : Centered μ A w) (hw' : Tests w M) (hM : 0 ≤ M)
    (hρ : Measurable ρ) (hQ : Q.det ≠ 0) (hl : MomentLimit Ω ψ ρ a Q)
    (hd : 0 < d) (hc : IsCompact D) (R : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ h q, Choice dom ψ a D w h A B C R ε r q := by
  obtain ⟨_,_,_,_,C,hC,ht⟩ := physical_selector dom hψ ha hs hw hw' hM hρ hQ hl
  obtain ⟨B,hB,hb⟩ := packet_endpoint dom hψ ha hs hd hc (C*R) he
  refine ⟨B,hB,C,hC,?_⟩
  filter_upwards [ht,hb,self_mem_nhdsWithin] with r h hr hr'
  obtain ⟨q,hq,hsel⟩ := h
  have hh (v : Fin (n+1) → ℝ) (hv : ‖v‖ ≤ R) :=
    hr.2 q hq _ ((hsel.bound v).trans (mul_le_mul_of_nonneg_left hv hC))
  exact ⟨_,_,hr',hr.1,hq,hsel,fun v hv _ ht => (hh v hv).1 _ ht,
    fun v hv => (hh v hv).2⟩

end SingleControl.Injection
