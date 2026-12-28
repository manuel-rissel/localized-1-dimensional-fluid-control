module
public import SingleControl.InjectUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Time translation of packets with geometrically separated ages -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


def earlier (a : ℝ → ℝ) (σ t : ℝ) := a (t/σ^2)/σ

theorem Window.earlier_smooth (h : Window a) (σ : ℝ) : ContDiff ℝ ∞ (earlier a σ) :=
  (h.smooth.comp (contDiff_id.div_const _)).div_const _

theorem Window.earlier_support (h : Window a) (hs : σ ∈ Ioc (0:ℝ) 1) :
    tsupport (earlier a σ) ⊆ Ioo 0 1 := by
  have hh : tsupport (earlier a σ) ⊆ tsupport (a ∘ fun t => t/σ^2) :=
    tsupport_comp_subset (g := fun x => x/σ) (zero_div _) _
  intro t ht
  have hv := h.support (tsupport_comp_subset_preimage a (continuous_id.div_const _) (hh ht))
  change 0 < t/σ^2 ∧ t/σ^2 < 1 at hv
  have hp := pow_pos hs.1 2
  exact ⟨by simpa using (lt_div_iff₀ hp).mp hv.1,
    ((div_lt_one hp).mp hv.2).trans_le (by nlinarith [hs.1,hs.2])⟩

def startTime (r σ : ℝ) := r^2-(σ*r)^2

theorem starting (hr : 0 < r) (hs : σ ∈ Ioc (0:ℝ) 1) :
    startTime r σ ∈ Icc 0 (r^2) :=
  ⟨sub_nonneg.mpr (pow_le_pow_left₀ (mul_pos hs.1 hr).le
    (mul_le_of_le_one_left hr.le hs.2) 2),sub_le_self _ (sq_nonneg _)⟩

theorem before_start (ha : Window a) (hr : 0 < r) (hs : 0 < σ)
    {t : ℝ} (ht : t ≤ startTime r σ) : signal r (earlier a σ) t = 0 := by
  have hh : 1 ≤ age r t / σ^2 := by
    rw [le_div_iff₀ (by positivity : 0 < σ^2),one_mul,age,le_sub_comm,
      div_le_iff₀ (by positivity : 0 < r^2)]
    unfold startTime at ht
    linarith [show t ≤ r^2-(σ*r)^2 from ht]
  have he : a (age r t / σ^2) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hh.not_gt (ha.support ht).2)
  rw [signal,earlier,he,zero_div,zero_div]

theorem after_start (a : ℝ → ℝ) (hr : 0 < r) (hs : 0 < σ) (t : ℝ) :
    signal r (earlier a σ) (startTime r σ+t) = signal (σ*r) a t := by
  have he : age r (startTime r σ+t) / σ^2 = age (σ*r) t := by
    unfold age startTime
    field_simp
    ring
  rw [signal,earlier,he,signal]
  field_simp

theorem late_path (dom : Domain Ω Γ) (ha : Window a) (hr : 0 < r)
    (hs : σ ∈ Ioc (0:ℝ) 1)
    (hp : WallPath 1 (r^2) 0 P G (fun t x => signal r (earlier a σ) t*u x))
    (h₀ : P 0 = 0) :
    ∃ (Q : ℝ → Scalar Ω) (D : ℝ → H Ω),
      WallPath 1 ((σ*r)^2) 0 Q D (fun t x => signal (σ*r) a t*u x) ∧
      Q 0 = 0 ∧ Q ((σ*r)^2) = P (r^2) := by
  have ht := starting hr hs
  have hp' := hp.translate (a := 0) le_rfl ht.1 ht.2
  simp only [sub_zero,zero_add] at hp'
  have hz := hp'.zero dom zero_le_one (by rw [h₀]; exact Lp.coeFn_zero ℝ 2 _)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun t h _ _ => by
      rw [before_start ha hr hs.1 h.2,zero_mul])) (right_mem_Icc.mpr ht.1)
  have hh := hp.translate ht.1 ht.2 le_rfl
  simp only [show r^2 - startTime r σ = (σ*r)^2 by unfold startTime; ring,
    Pi.zero_apply,after_start a hr hs.1] at hh
  refine ⟨_,_,hh,?_,?_⟩
  · simpa only [add_zero] using hz
  · simp [startTime]

theorem same_output (dom : Domain Ω Γ) {v : Plane → ℝ}
    (hp : WallPath 1 (r^2) 0 P G (fun t x => a t*u x)) (h₀ : P 0 = 0)
    (hq : WallPath 1 (r^2) 0 z J (fun t x => a t*v x)) (h₁ : z 0 = 0)
    (he : EqOn u v (frontier Ω)) : P (r^2) = z (r^2) := by
  have hi : ∀ᵐ x ∂volume.restrict Ω, (P-z) 0 x = 0 := by
    rw [Pi.sub_apply,h₀,h₁,sub_self]
    exact Lp.coeFn_zero ℝ 2 _
  have h := (hp.sub hq).zero dom zero_le_one hi
    (Eventually.of_forall fun _ x hx => by rw [he hx,sub_self])
    (right_mem_Icc.mpr (sq_nonneg _))
  exact sub_eq_zero.mp h

theorem selected_heat (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (ha : Window a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ r > 0, ∀ σ ∈ Ioc (0:ℝ) 1, σ*r = t →
      ∀ (u : Plane → ℝ) (P : ℝ → Scalar Ω) (G : ℝ → H Ω), EqOn u ψ (frontier Ω) →
      WallPath 1 (r^2) 0 P G (fun t x => signal r (earlier a σ) t*u x) → P 0 = 0 →
      UnitHeat Ω ψ M (σ*r) (P (r^2)) := by
  obtain ⟨M,hM,hm⟩ := unit_outputs dom hψ hn ha
  refine ⟨M,hM,?_⟩
  filter_upwards [hm] with t ht
  intro r hr σ hs he u P G hu hp h₀
  rw [← he] at ht
  obtain ⟨v,z,J,hv,hz,h₁,h⟩ := ht
  obtain ⟨Q,D,hq,h₂,hout⟩ := late_path dom ha hr hs hp h₀
  rw [← hout,same_output dom hq h₂ hz h₁ (hu.trans hv.symm)]
  exact h

end SingleControl.Injection
