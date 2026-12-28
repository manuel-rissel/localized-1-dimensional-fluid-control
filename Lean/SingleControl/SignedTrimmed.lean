module
public import SingleControl.SignedDeparture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An inlet clearance constant independent of the physical word -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


def Trimmed (m : Cut.OutwardLift p Y) (N : Set Plane) (r : ℝ) : Prop :=
  0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) d, x ∉ N →
    ∀ y ∈ inlet c, 4*r*d ≤ dist x y

theorem trimmed (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y)
    (ho : IsOpen N) (hn : c.ξ 0 ∈ N) (hn' : c.ξ c.L ∈ N) :
    ∃ r, Trimmed m N r := by
  obtain ⟨ψ,hs,hi,hw,hd⟩ := wall_derivative dom m
  let speed (x : Plane) := fderiv ℝ ψ x (m.Z x)
  have hc : Continuous speed := (hs.continuous_fderiv (by simp)).clm_apply m.smooth.continuous
  have hk : IsCompact (inlet c) := isCompact_Icc.image c.smooth.continuous
  have hv : ∀ x ∈ inlet c ∩ Nᶜ, 0 < speed x := by
    rintro _ ⟨⟨v,hv,rfl⟩,hx⟩
    have hh : v ∈ Ioo 0 c.L :=
      ⟨lt_of_le_of_ne hv.1 (fun he => hx (he ▸ hn)),
       lt_of_le_of_ne hv.2 (fun he => hx (he.symm ▸ hn'))⟩
    exact (p.in_pos _ hh).trans_eq (hd v hh).symm
  obtain ⟨l,hl,hmin⟩ := (hk.inter_right ho.isClosed_compl).exists_forall_le' hc.continuousOn hv
  have hu : inlet c ⊆ N ∪ {x | l/2 < speed x} := by
    intro y hy
    by_cases hh : y ∈ N
    · exact Or.inl hh
    exact Or.inr ((half_lt_self hl).trans_le (hmin y ⟨hy,hh⟩))
  obtain ⟨ρ,hρ,hth⟩ := hk.exists_thickening_subset_open
    (ho.union (isOpen_lt continuous_const hc)) hu
  obtain ⟨S,hS⟩ := dom.bounded.closure.subset_closedBall (0:Plane)
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:Plane) S) (isCompact_closedBall _ _)
  let R := (K:ℝ) + 1
  have hR : 0 < R := by unfold R; positivity
  let r := l / (16 * R)
  have hr : 0 < r := by unfold r; positivity
  have he := departure (ε := l/4) m hs hi
    (dom.bounded.isCompact_closure.inter_right (isClosed_le (continuous_const (y := l/2)) hc))
    (fun _ hx => (show l/4 < l/2 by linarith).trans_le hx.2)
  refine ⟨r,hr,?_⟩
  filter_upwards [he,Ioo_mem_nhdsGT (div_pos hρ (show 0 < 4*r by positivity))] with d hz hd'
  intro x hx hn y hy
  by_cases hy' : dist x y < ρ
  · have hu' := hth (mem_thickening_iff.mpr ⟨y,hy,hy'⟩)
    have hx' := Cut.initial_sub m.flow hd'.1.le hx
    have hs' : l/4*d ≤ -ψ x := hz x hx ⟨hx',(show l/2 < speed x from hu'.resolve_left hn).le⟩
    have hy'' : y ∈ closure Ω := by
      obtain ⟨v,hv,rfl⟩ := hy
      exact (c.frontier_mem dom (Or.inl hv)).1
    have hlip := hK.dist_le_mul x (hS hx') y (hS hy'')
    rw [Real.dist_eq,hw y hy,sub_zero,abs_of_nonpos (hi _ hx')] at hlip
    have hm : R*(4*r*d) = l/4*d := by unfold r; field_simp; ring
    apply le_of_mul_le_mul_left _ hR
    rw [hm]
    exact (hs'.trans hlip).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  rw [mul_comm (4*r)]
  exact ((lt_div_iff₀ (by positivity)).mp hd'.2).le.trans (not_lt.mp hy')

theorem Trimmed.scale (ht : Trimmed m N r) (hA : 0 < A) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h), x ∉ N →
      ∀ y ∈ inlet c, 4*(r*A)*h ≤ dist x y := by
  have hv : Tendsto (fun h => A*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun h : ℝ => A*h) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hA hh
  filter_upwards [hv.eventually ht.2] with h hh
  intro x hx hn y hy
  rw [show 4*(r*A)*h = 4*r*(A*h) by ring]
  exact hh _ hx hn _ hy

end SingleControl.Signed
