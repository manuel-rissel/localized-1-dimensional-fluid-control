module
public import SingleControl.JointWallPiece
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A nonpositive normal amplitude permits zero effective vorticity trace -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem one_background (h : Control d d α) :
    Cone.Background d d (tsupport α) (fun _ : Unit => α) :=
  ⟨fun _ => h,h.compact,h.support,fun _ => Subset.refl _,fun n =>
    (h.smooth.continuous_iteratedDeriv n (by simp)).comp continuous_snd⟩

theorem trace_zero (ht : ⇑(g t) =ᵐ[Cone.Inlet.ds c] fun y => α t * φ y)
    (ha : α t = 0) : g t = 0 := by
  refine Lp.ext ?_
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy hy'
  rw [hy,hy',ha,zero_mul,Pi.zero_apply]

theorem cancel_trace (hφ : Inlet.Trace c φ) (hg : JointTrace c φ α g)
    (hn : ∀ t, α t ≤ 0) (m : Densities c) :
    ∀ᵐ t ∂time d, (-g) t ∈ (Cone.Inlet.directions m φ).carrier := by
  filter_upwards [hg,Lp.coeFn_neg g] with t ht ht'
  rw [ht',Pi.neg_apply]
  refine (Cone.Inlet.mem m hφ _).mpr
    ⟨fun _ => -α t,measurable_const,fun _ => neg_nonneg.mpr (hn t),?_⟩
  filter_upwards [ht,Lp.coeFn_neg (g t)] with y hy hy'
  rw [hy',Pi.neg_apply,hy]
  ring

theorem ConeRealization.negative (h : ConeRealization dom m Y φ) (hφ : Inlet.Trace c φ)
    [CompactSpace K] [T2Space K] (hd : 0 < d) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) (hα : Control d d α)
    (hn : ∀ t, α t ≤ 0) :
    ∃ B : Unit → ℝ → ℝ, Realizes dom Y φ X f (fun _ => α) (0 : C(Unit,Signals c d)) B η ε := by
  obtain ⟨G,hG⟩ := traces (A := fun _ : Unit => α) hφ
    (hα.smooth.continuous.comp continuous_snd) d
  have hi : tsupport α ⊆ Ioo 0 d := by simpa only [sub_self] using hα.support
  have hoff : ∀ k, ∀ᵐ t ∂time d, t ∉ tsupport α → (-G) k t = 0 := by
    intro k
    change ∀ᵐ t ∂time d, t ∉ tsupport α → (-(G k)) t = 0
    filter_upwards [hG k,Lp.coeFn_neg (G k)] with t ht ht' hn'
    have ha : α t = 0 := Function.notMem_support.mp fun hn => hn' (subset_tsupport α hn)
    rw [ht',Pi.neg_apply,trace_zero ht ha,neg_zero]
  have hr := h hd hη he X f (one_background hα) G (-G) hG
    (fun k => cancel_trace hφ (hG k) hn m) hα.compact hi hoff
  rwa [add_neg_cancel] at hr

end SingleControl.JointWall
