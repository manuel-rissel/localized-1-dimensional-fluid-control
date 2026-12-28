module
public import SingleControl.InjectTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical wall packets are independent of their smooth extensions -/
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


/-- q records only the end values of the unit age packets. -/
def Packets (Ω : Set Plane) (ψ : Plane → ℝ) (b : Fin n → ℝ → ℝ) (r : ℝ)
    (q : Fin n → Scalar Ω) : Prop :=
  ∃ (u : Plane → ℝ) (P : Fin n → ℝ → Scalar Ω) (Y : Fin n → ℝ → H Ω),
    EqOn u ψ (frontier Ω) ∧
    (∀ j, WallPath 1 (r^2) 0 (P j) (Y j) (fun t x => signal r (b j) t*u x)) ∧
    (∀ j, P j 0 = 0) ∧ (∀ j, P j (r^2) = q j)

theorem physical_packets (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hs : ∀ j, tsupport (b j) ⊆ Ioo 0 1) :
    ∃ q : ℝ → Fin n → Scalar Ω, ∀ᶠ r : ℝ in 𝓝[>] 0, Packets Ω ψ b r (q r) := by
  classical
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ q, Packets Ω ψ b r q := by
    obtain ⟨K,_,hk⟩ := scaled_lifts dom hψ
    filter_upwards [hk,self_mem_nhdsWithin] with r hr hr'
    obtain ⟨u,hu,L,hl⟩ := hr
    obtain ⟨P,Y,hp,h₀⟩ := packet_family dom (show 0 < r from hr') hl hb hs
    exact ⟨fun j => P j (r^2),u,P,Y,hu,hp,h₀,fun _ => rfl⟩
  let q (r : ℝ) := if hr : ∃ q, Packets Ω ψ b r q then hr.choose else 0
  refine ⟨q,?_⟩
  filter_upwards [h] with r hr
  rw [show q r = _ from dite_eq_left hr]
  exact hr.choose_spec

theorem Packets.unique (dom : Domain Ω Γ) {q q' : Fin n → Scalar Ω}
    (h : Packets Ω ψ b r q) (h' : Packets Ω ψ b r q') : q = q' := by
  obtain ⟨u,P,Y,hu,hP,h₀,hq⟩ := h
  obtain ⟨u',P',Y',hu',hP',h₀',hq'⟩ := h'
  funext j
  have hinit : ∀ᵐ x ∂μ, (P j - P' j) 0 x = 0 := by
    rw [Pi.sub_apply,h₀,h₀',sub_self]
    exact Lp.coeFn_zero ℝ 2 _
  have he := ((hP j).sub (hP' j)).zero dom zero_le_one hinit
    (Eventually.of_forall fun _ x hx => by rw [hu hx,hu' hx,sub_self])
    (right_mem_Icc.mpr (sq_nonneg _))
  rw [Pi.sub_apply,hq,hq'] at he
  exact sub_eq_zero.mp he

variable {b' : Fin (n+1) → ℝ → ℝ}

def Realized (dom : Domain Ω Γ) (ψ : Plane → ℝ) (b : Fin (n+1) → ℝ → ℝ) (d r : ℝ)
    (v : Fin (n+1) → ℝ) (x : Scalar Ω) (F : Reset.Drive Ω d) (z : ℝ → Scalar Ω) :=
  ∃ (u : Plane → ℝ) (G : ℝ → H Ω), EqOn u ψ (frontier Ω) ∧
    Vorticity dom (r^2) x (fun t => F (d-r^2+t))
      (fun t y => signal r (train b v) t * u y) z G

theorem packet_endpoint (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ j, ContDiff ℝ ∞ (b' j)) (hs : ∀ j, tsupport (b' j) ⊆ Ioo 0 1)
    (hd : 0 < d) (hc : IsCompact D) (A : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, r^2 < d ∧
      ∀ q, Packets Ω ψ b' r q → ∀ c : Fin (n+1) → ℝ, ‖c‖ ≤ A →
        (∀ t ∈ Icc 0 (r^2), |∫ s in (0:ℝ)..t, signal r (train b' c) s| ≤ B*r) ∧
        ∀ {x : Scalar Ω}, ‖x‖ ≤ min 1 (ε/2) → ∀ F ∈ D,
        ∃ z, Realized dom ψ b' d r c x F z ∧ ‖z (r^2)-weighted q c‖ < ε := by
  obtain ⟨B,hB,h⟩ := packet_injection dom hψ hb hs hd hc A he
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨ht,u,P,Y,hu,hP,h₀,hh⟩ := hr
  refine ⟨ht,?_⟩
  intro q hq c hA
  have hq' : Packets Ω ψ b' r (fun j => P j (r^2)) := ⟨u,P,Y,hu,hP,h₀,fun _ => rfl⟩
  rw [Packets.unique dom hq hq']
  obtain ⟨_,_,hprim,hz⟩ := hh c hA
  refine ⟨hprim,?_⟩
  intro x hx F hf
  obtain ⟨z,G,hz,hb⟩ := hz hx F hf
  exact ⟨z,⟨u,G,hu,hz⟩,hb _ (right_mem_Icc.mpr (sq_nonneg _))⟩

end SingleControl.Injection
