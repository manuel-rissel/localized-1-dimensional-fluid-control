module
public import SingleControl.InjectEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing physical injection without heat kernel asymptotics -/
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


variable {f : Plane → ℝ}

/-- One list of smooth windows and common bounds suffice for every smaller radius.
The time scales come from a triangular system of tests on nested wall collars. -/
theorem geometric_injection (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (hm : flux Ω ψ f ≠ 0)
    (hw : Centered μ A w) (hw' : Tests w M) (hM : 0 ≤ M)
    (hd : 0 < d) (hc : IsCompact D) (R : ℝ) (he : 0 < ε) :
    ∃ a : Fin (n+1) → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (a j)) ∧
      (∀ j, tsupport (a j) ⊆ Ioo 0 1) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ h q, Choice dom ψ a D w h A B C R ε r q := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨a,ha⟩ := window_exists
  obtain ⟨K,_,s,hs,L,hL,hℓ⟩ := cumulative_packets dom hf hψ hn hm ha n A
  let b (i : Fin (n+1)) := earlier a (s i)
  have hb (i) : ContDiff ℝ ∞ (b i) := ha.earlier_smooth _
  have hs' (i) : tsupport (b i) ⊆ Ioo 0 1 := ha.earlier_support (hs i)
  obtain ⟨q,hq⟩ := physical_packets dom hψ hb hs'
  obtain ⟨δ,hδ,hδ'⟩ := kernel_scale n hM (zero_le_one : (0:ℝ) ≤ 1)
  let C := L*(1+1/δ+1)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨B,hB,hb'⟩ := packet_endpoint dom hψ hb hs' hd hc (C*R) he
  refine ⟨b,hb,hs',B,hB,C,hC,?_⟩
  filter_upwards [hq,hℓ,hb',self_mem_nhdsWithin] with r hp hdet hr hr'
  have h := hdet _ hp
  have hsel := make_selector hw hw' (probe_tests hf.smooth s K r)
    (P := columns (q r)) (fun j => (Lp.memLp (q r j)).integrable (by norm_num))
    zero_le_one hδ hδ' h.1 hL h.2
  have hh (v : Fin (n+1) → ℝ) (hv : ‖v‖ ≤ R) :=
    hr.2 _ hp _ ((hsel.bound v).trans (mul_le_mul_of_nonneg_left hv hC))
  exact ⟨_,_,hr',hr.1,hp,hsel,fun v hv _ ht => (hh v hv).1 _ ht,
    fun v hv => (hh v hv).2⟩
end SingleControl.Injection
