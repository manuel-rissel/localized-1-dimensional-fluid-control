module

public import SingleControl.CollarBoundaryShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Local comparison with a fixed inverse branch and a moving physical point
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (a.standard B ho hs) z f R}


theorem site_dist (a : Aligned f c θ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (hu : u ∈ Ioo B.low B.high) (hd : 0 ≤ d) :
    dist (site B i u d) (c.ξ (B.a i u)) ≤ d := by
  let s := Aligned.branch θ B i u
  have hn : ‖f.n s‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [f.unit s,sq_nonneg (f.n s).1,sq_nonneg (f.n s).2]
  rw [← a.site B i hu d,Frame.chart,dist_eq_norm,Aligned.branch,
    a.point _ (Ioo_subset_Icc_self (Aligned.interior B i hu)),sub_right_comm,sub_self,
    zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd hn

theorem approach (a : Aligned f c θ) (hu : u ∈ Ioo B.low B.high)
    (hd : d ∈ Ioc 0 (r/2)) (hx : dist x (site B i u d) ≤ C*h) (hh : C*h < r/2) :
    dist x (c.ξ (B.a i u)) ≤ r :=
  (dist_triangle _ _ _).trans ((add_le_add (hx.trans hh.le)
    ((site_dist a B i hu hd.1.le).trans hd.2)).trans_eq (add_halves _))

structure Anchor (P : Projection (a.standard B ho hs) z f R)
    (i : Inlet.Fibre p t) (u d h M : ℝ) : Prop where
  shell_mem : ∀ x, dist x (site B i u d) ≤ M*h → x ∈ shell f (R/4)
  chart : ∀ x ∈ Ω, dist x (site B i u d) ≤ M*h → ∀ S,
    OnBranch B U i R h x S ↔ P.scaled h x ∈ S

theorem Anchor.locate (e : Anchor P i u d h M) (band : Band f Ω E δ R) (hh : 0 < h)
    (hx : dist x (site B i u d) ≤ M*h) (hy : 0 < (P.scaled h x).2)
    {S : Set Plane} (hv : P.scaled h x ∈ S) :
    x ∈ Ω ∧ OnBranch B U i R h x S := by
  have hr := (P.side band hh (e.shell_mem x hx)).mpr hy
  exact ⟨hr,(e.chart x hr hx _).mpr hv⟩

theorem Anchor.read (e : Anchor P i u d h M) (band : Band f Ω E δ R)
    (hx : dist x (site B i u d) ≤ M*h) (hy : OnBranch B U i R h x {y}) :
    P.scaled h x = y := (e.chart x (hy.region a band hs).1 hx _).mp hy

theorem anchors (a : Aligned f c θ) (band : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U) (M : ℝ) :
    ∃ (z : Scale L) (P : Projection (a.standard B ho hs) z f R),
      (a.standard B ho hs).Matches z K ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), Anchor P i u d h M := by
  let w := a.standard B ho hs
  obtain ⟨V,hv,hk',hs',hc'⟩ := exists_open_between_and_isCompact_closure hc ho hk
  obtain ⟨z,hz⟩ := w.regularize hc' hs'
  obtain ⟨P⟩ := projection_exists band w z
  have hw : w.Matches z K := fun s h => hz s (subset_closure (hk' h))
  have he := exact_eventually P band hc hv hk' (subset_closure.trans hs')
    (fun _ ht => hz _ (subset_closure ht)) M
  refine ⟨z,P,hw,?_⟩
  filter_upwards [he,retained_eventually a band ho hs hc hk M,
    room_eventually P band M zero_lt_one] with h h₁ h₂ h₃
  intro i u hu d hd
  obtain ⟨hx,hx',_⟩ := incident P band hw ((a.speed B ho hs i (hk hu)).symm ▸ hu) hd h
  rw [a.site B i (hs (hk hu))] at hx hx'
  have h₄ := (h₃ _ hx hx').thick
  exact ⟨h₄,fun _ hy hm _ => exact_branch a band ho hs hk P h₁ h₂ hu hd ⟨hy,h₄ _ hm⟩ hm⟩

end SingleControl.CollarWave
