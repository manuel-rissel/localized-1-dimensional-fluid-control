module
public import SingleControl.InjectSeparate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A unit window and the wall solution at any smaller scale -/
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


structure Window (a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  support : tsupport a ⊆ Ioo 0 1
  nonnegative : ∀ t, 0 ≤ a t
  integral : (∫ t in (0:ℝ)..1, a t) = 1

theorem window_exists : ∃ a, Window a := by
  obtain ⟨j,hj⟩ := (Ages.narrow (s := 1/2)
    (isOpen_Ioo.mem_nhds (show (1:ℝ)/2 ∈ Ioo 0 1 by constructor <;> norm_num))).exists
  refine ⟨Ages.pulse j (1/2), (Ages.window _ _).contDiff_normed,hj,
    (Ages.window _ _).nonneg_normed,?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => image_eq_zero_of_notMem_tsupport (fun h => ht (hj h)))]
  exact (Ages.window _ _).integral_normed

theorem Window.total (h : Window a) (hr : 0 < r) :
    (∫ t in (0:ℝ)..(r^2), signal r a t) = r := by
  have hh : (∫ t in (0:ℝ)..(r^2), a (age r t)) =
      r^2 • ∫ t in (0:ℝ)..1, a (1-t) := by
    have ht := intervalIntegral.integral_comp_div (fun y => a (1-y))
      (a := 0) (b := r^2) (c := r^2) (by positivity : r^2 ≠ 0)
    rwa [zero_div,div_self (by positivity : r^2 ≠ 0)] at ht
  unfold signal
  rw [intervalIntegral.integral_div,hh,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero,h.integral,smul_eq_mul]
  field_simp

theorem Window.duration (h : Window a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, Pulse r B (signal r a) (signalSlope r a) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (h.smooth.continuous.prodMk (smooth_deriv h.smooth).continuous).continuousOn
  refine ⟨|B|,abs_nonneg _,fun _ hr => signal_pulse hr h.smooth h.support (abs_nonneg _) ?_⟩
  intro t ht
  have ht' := (hB t ht).trans (le_abs_self _)
  simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ht'

theorem positive_heat (dom : Domain Ω Γ) (hp : WallPath 1 S 0 P G (fun t x => a t*u x))
    (h₀ : P 0 = 0) (hs : 0 ≤ S) (ha : ∀ t, 0 ≤ a t)
    (hu : ∀ x ∈ frontier Ω, 0 ≤ u x) : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ P S x := by
  have hi : ∀ᵐ x ∂volume.restrict Ω, (-P) 0 x ≤ 0 := by
    rw [Pi.neg_apply,h₀,neg_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy
    rw [hy]
    exact le_rfl
  have he := hp.neg.upper dom zero_le_one hi
    (Eventually.of_forall (fun t x hx => neg_nonpos.mpr (mul_nonneg (ha _) (hu _ hx))))
    (right_mem_Icc.mpr hs)
  rw [Pi.neg_apply] at he
  filter_upwards [he,Lp.coeFn_neg (P S)] with x hx hy
  rwa [hy,Pi.neg_apply,neg_nonpos] at hx

theorem unit_outputs (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (ha : Window a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ (u : Plane → ℝ) (P : ℝ → Scalar Ω) (G : ℝ → H Ω), EqOn u ψ (frontier Ω) ∧
      WallPath 1 (r^2) 0 P G (fun t x => signal r a t*u x) ∧ P 0 = 0 ∧
      UnitHeat Ω ψ M r (P (r^2)) := by
  obtain ⟨K,hK,hl⟩ := scaled_lifts dom hψ
  obtain ⟨B,hB,h⟩ := ha.duration
  refine ⟨10*B^2*K,by positivity,?_⟩
  filter_upwards [hl,self_mem_nhdsWithin] with r hs hr'
  have hr : 0 < r := hr'
  obtain ⟨u,hu,L,hL⟩ := hs
  obtain ⟨P,G,hp,h₀,hz,hg⟩ := heat_profile dom hr hL (h r hr)
  have he := positive_heat dom hp h₀ (sq_nonneg _) (fun _ => div_nonneg (ha.nonnegative _) hr.le)
    (fun x hx => (hu hx).symm ▸ hn x hx)
  exact ⟨u,P,G,hu,hp,h₀,u,signal r a,P,G,hu,ha.total hr,hp,h₀,hz,hg,he,rfl⟩

end SingleControl.Injection
