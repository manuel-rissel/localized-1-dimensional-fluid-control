module

public import SingleControl.CollarFreeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic decay away from the active wall patches
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {s r : ℝ}

def ClearPatch (w : Wall L U) (f : Frame L) (l : Leg U) (r : ℝ) (x : Plane) : Prop :=
  ∀ s, w.q s ∈ tsupport l.a.toFun → r ≤ dist x (f.point s)

theorem depth_ge_dist (f : Frame L) (s : ℝ) (hd : 0 ≤ d) :
    dist (f.chart s d) (f.point s) ≤ d := by
  rw [dist_eq_norm,Frame.chart,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd (f.unit_norm s)

namespace Profile
variable (p : Profile L R)

theorem zero_speed (b : Band f Ω E δ R) (hh : 0 < h) (hd : d ∈ Ioo 0 δ)
    (hs : s ∉ tsupport p.S) :
    Extension.field (p.physical f h) (f.chart s d) = 0 := by
  have he : p.S =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hs
  rw [p.velocity_formula b hh s hd]
  simp [Fd,Fs,he.self_of_nhds,he.deriv_eq]

theorem off_patch (b : Band f Ω E δ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ω, ∀ r > 0,
      (∀ s ∈ tsupport p.S, r ≤ dist x (f.point s)) →
      ‖Extension.field (p.physical f h) x‖ ≤ M*h^2/r := by
  obtain ⟨c,hc⟩ := p.rate
  obtain ⟨B,hB,hb⟩ := p.speed_estimate b hc
  have hp := hc.1
  refine ⟨B/c,by positivity,?_⟩
  intro h hh x hx r hr he
  have hh' := hh.1
  rw [← b.regular,b.tube.part] at hx
  rcases hx with ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩|hx
  · change ‖Extension.field (p.physical f h) (f.chart s d)‖ ≤ _
    by_cases hs : s ∈ tsupport p.S
    · have h₀ := (he s hs).trans (depth_ge_dist f s hd.1.le)
      apply (hb h hh s d hd).trans
      rw [exp_neg,← div_eq_mul_inv]
      calc
        _ ≤ B*h / (c*(r/h)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₀ hh'.le) hp.le).trans
            ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
        _ = B/c*h^2/r := by field_simp
    rw [p.zero_speed b hh.1 hd hs,norm_zero]
    positivity
  rw [p.velocity_core b h hx,norm_zero]
  positivity

end Profile

theorem Wall.packet_support (w : Wall L U) (χ : Cut R) (ha : w.Matches z (tsupport l.a.toFun)) :
    tsupport (w.packet z χ l ha).S ⊆ w.q ⁻¹' tsupport l.a.toFun := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage w.smooth_q.continuous)
  intro s hs
  by_contra he
  exact hs (by simp [Wall.packet,image_eq_zero_of_notMem_tsupport
    (show w.q s ∉ tsupport l.a.toFun from he)])

theorem Wall.off_patch (w : Wall L U) (b : Band f Ω E δ R) (dom : Domain Ω Γ) (l : Leg U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Ω, ∀ r ∈ Ioc (0:ℝ) 1,
      ClearPatch w f l r x → ‖(w.program b dom h l).flow.Z x‖ ≤ M*h^2/r := by
  obtain ⟨z,hz⟩ := w.regularize l.a.compact l.a.inside
  obtain ⟨χ⟩ := b.cutoff
  obtain ⟨C,hC,hc⟩ := major_correction b dom z χ hz (w.major l)
  obtain ⟨B,hB,hb⟩ := (w.packet z χ l hz).off_patch b
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hc,eventually_small] with h ht hh
  intro x hx r hr he
  rw [add_mul,add_div]
  apply (norm_le_norm_sub_add _ _).trans
  exact add_le_add ((ht _ (w.program_coeff b dom h l) x hx).trans
    (le_div_self (by positivity) hr.1 hr.2))
    (hb h hh x hx r hr.1 (fun s hs => he s (w.packet_support χ hz hs)))

theorem Wall.off_patch_closure (w : Wall L U) (b : Band f Ω E δ R)
    (dom : Domain Ω Γ) (l : Leg U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, ∀ r ∈ Ioc (0:ℝ) 1,
      ClearPatch w f l r x → ‖(w.program b dom h l).flow.Z x‖ ≤ M*h^2/r := by
  obtain ⟨C,hC,hc⟩ := w.off_patch b dom l
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc] with h ht
  intro x hx r hr he
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h₁ := (w.program b dom h l).flow.smooth.continuous.norm.continuousAt
    (x := x) |>.continuousWithinAt (s := Ω)
  apply le_of_tendsto h₁
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr.1))] with y hy hd
  have hh : ClearPatch w f l (r/2) y := by
    intro s hs
    have hd' : dist y x < r/2 := hd
    linarith [he s hs,dist_triangle x y (f.point s),dist_comm x y]
  exact (ht y hy (r/2) ⟨half_pos hr.1,by linarith [hr.2]⟩ hh).trans_eq
    (by have := hr.1; field_simp)

theorem Wall.compact_speed (w : Wall L U) (b : Band f Ω E δ R)
    (dom : Domain Ω Γ) (l : Leg U) {S : Set Plane} (hc : IsCompact S) (hs : S ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ S,
      ‖(w.program b dom h l).flow.Z x‖ ≤ M*h^2 := by
  have ho : IsOpen Ω := b.regular ▸ (show IsOpen (interior (closure Ω)) from isOpen_interior)
  obtain ⟨r,hr,ht⟩ := hc.exists_thickening_subset_open ho hs
  obtain ⟨M,hM,hm⟩ := w.off_patch b dom l
  refine ⟨M/min r 1,by positivity,?_⟩
  filter_upwards [hm] with h he
  intro x hx
  have h₁ : ClearPatch w f l (min r 1) x := by
    intro s _
    apply le_of_not_gt
    intro h'
    have hp : f.point s ∈ frontier Ω := b.wall.symm ▸ mem_range_self s
    apply hp.2
    rw [ho.interior_eq]
    exact ht (Metric.mem_thickening_iff.mpr
      ⟨x,hx,(dist_comm _ _).trans_lt (h'.trans_le (min_le_left _ _))⟩)
  exact (he x (hs hx) _ ⟨lt_min hr zero_lt_one,min_le_right _ _⟩ h₁).trans_eq (by ring)

end SingleControl.CollarWave
