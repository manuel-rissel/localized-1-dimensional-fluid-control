module

public import SingleControl.PulseNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linear decay of the potential at the wall

Compare the potential in the collar with an exponential function of
the depth, using the global bound for the data at the inner interface.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K B N : ℝ} {A E : Set Plane} {ψ p : Plane → ℝ} {f : Frame L}

namespace Tube
variable (T : Tube f A E δ)
include T

private lemma collar_compare (hψ : Twice A ψ) (hw : ∀ x ∈ frontier A, ψ x = 0)
    {u v w : ℝ → ℝ} (hu : ∀ y, HasDerivAt u (v y) y) (hv : ∀ y, HasDerivAt v (w y) y)
    (h₀ : u 0 = 0) (hout : ∀ s, ψ (f.chart s δ) ≤ u δ)
    (hs : ∀ s, ∀ d ∈ Ioo (0:ℝ) δ, w d + f.gamma s d * v d < laplace ψ (f.chart s d))
    {s d : ℝ} (hs₀ : s ∈ Icc 0 L) (hd : d ∈ Ioo 0 δ) : ψ (f.chart s d) ≤ u d := by
  by_contra! h
  let F := fun p : Plane => ψ (f.map p) - u p.2
  have hc : ContinuousOn F (Icc 0 L ×ˢ Icc 0 δ) :=
    (hψ.cont.comp f.cmap.continuousOn (fun p hp => T.chart_mem p.1
      ⟨hp.2.1,by linarith [hp.2.1,hp.2.2]⟩)).sub
      ((continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt).comp
        continuous_snd).continuousOn
  have hmem : (s,d) ∈ Icc 0 L ×ˢ Icc 0 δ :=
    ⟨hs₀,Ioo_subset_Icc_self hd⟩
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,hF⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(s,d),hmem⟩ hc
  change y ∈ Icc (0:ℝ) δ at hy
  have hh : ψ (f.chart s d) - u d ≤ ψ (f.chart r y) - u y := hF hmem
  have hy' : y ∈ Ioo (0:ℝ) δ := by
    constructor
    · refine lt_of_le_of_ne hy.1 ?_
      intro he'
      rw [← he',h₀,f.at_wall] at hh
      have hq : f.point r ∈ frontier A := by rw [T.wall]; exact mem_range_self _
      linarith [hw _ hq]
    · refine lt_of_le_of_ne hy.2 ?_
      intro he'
      rw [he'] at hh
      linarith [hout r]
  have hmy : IsMaxOn (fun q => ψ (f.chart r q)-u q) (Icc 0 δ) y :=
    fun q hq => hF (a := (r,q)) ⟨hr,hq⟩
  have hmx (q : ℝ) : ψ (f.chart q y) ≤ ψ (f.chart r y) := by
    have hp : Function.Periodic (fun q => f.chart q y) L := fun q => f.add_period q y
    have hq := hp.zsmul (toIcoDiv f.length 0 q) (toIcoMod f.length 0 q)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hq
    rw [hq]
    exact (sub_le_sub_iff_right (u y)).mp (hF (a := (toIcoMod f.length 0 q,y))
      ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length q),hy⟩)
  exact (hs r y hy').not_ge (T.critical hψ hy' hu (hv y) hmy hmx)

lemma curvature_upper :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s, ∀ d ∈ Ioo 0 δ, f.gamma s d ≤ N := by
  obtain ⟨N,hN,he⟩ := f.bound_total T.depth
    (contDiff_const (c := (0 : Plane)) : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Plane => (0:Plane))) T.regular
  refine ⟨N,hN,fun s d hd => ?_⟩
  have hh := he s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  unfold Frame.total at hh
  exact (le_abs_self _).trans (by
    linarith [abs_nonneg (f.mu s d),abs_nonneg (f.beta s d),
      abs_nonneg (f.U (fun _ => 0) s d),abs_nonneg (f.V (fun _ => 0) s d),
      abs_nonneg (f.VD (fun _ => 0) s d)])

private lemma near_wall_upper (hB : 0 ≤ B)
    (hg : ∀ s, ∀ d ∈ Ioo 0 δ, f.gamma s d ≤ N) (hρ : ρ*N ≤ 1/2) (hr : ρ ≤ δ)
    (hp : Envelope f A E δ ρ K p)
    (hψ : Twice A ψ) (hw : ∀ x ∈ frontier A, ψ x = 0)
    (he : ∀ x ∈ interior A, -|p x| ≤ laplace ψ x) (hb : ∀ x ∈ A, ψ x ≤ B*ρ)
    {s d : ℝ} (hs : s ∈ Icc 0 L) (hd : d ∈ Ioo 0 δ) :
    ψ (f.chart s d) ≤ 2*(K+B+1)*d := by
  have hpos := hp.pos
  have hK := hp.nn
  let u := fun d : ℝ => 2*(K+B+1)*ρ*(1-exp (-(d/ρ)))
  let v := fun d : ℝ => 2*(K+B+1)*exp (-(d/ρ))
  let w := fun d : ℝ => -(2*(K+B+1)*exp (-(d/ρ))/ρ)
  have hu (d : ℝ) : HasDerivAt u (v d) d := by
    have hh := (((hasDerivAt_id' d).div_const ρ).neg.exp.const_sub 1).const_mul (2*(K+B+1)*ρ)
    refine hh.congr_deriv ?_
    simp only [Pi.neg_apply,v]
    field_simp
  have hv (d : ℝ) : HasDerivAt v (w d) d := by
    refine (((hasDerivAt_id' d).div_const ρ).neg.exp.const_mul (2*(K+B+1))).congr_deriv ?_
    simp only [Pi.neg_apply,w]
    ring
  refine (T.collar_compare hψ hw hu hv (by simp [u]) ?_ ?_ hs hd).trans ?_
  · intro s
    have ha := hb _ (T.chart_mem s ⟨T.depth.le,by linarith [T.depth]⟩)
    refine ha.trans ?_
    have h₁ : 2 ≤ exp (δ/ρ) :=
      (show 2 ≤ δ/ρ+1 by linarith [(one_le_div hpos).mpr hr]).trans (add_one_le_exp _)
    have h₂ : exp (-(δ/ρ)) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h₁
    unfold u
    exact (show B*ρ ≤ 2*(K+B+1)*ρ*(1/2) by
      nlinarith [mul_nonneg hK hpos.le]).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro s y hy
    have hi := T.inner s y ⟨hy.1,by linarith [hy.1,hy.2]⟩
    have h₁ : ρ*f.gamma s y ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (hg s y hy) hpos.le).trans hρ
    have h₂ : w y + f.gamma s y * v y < -(K*exp (-(y/ρ))/ρ) := by
      unfold w v
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg
        (show 0 ≤ K+B+1 by positivity) (exp_pos (-(y/ρ))).le),
        mul_nonneg hB (exp_pos (-(y/ρ))).le,exp_pos (-(y/ρ))]
    linarith [he _ hi,hp.collar s y (Ioo_subset_Icc_self hy)]
  · unfold u
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm,← le_div_iff₀ hpos]
    linarith [add_one_le_exp (-(d/ρ))]

theorem near_wall (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p ψ : Plane → ℝ,
    Envelope f A E δ ρ K p → Stream A p ψ →
      ∀ s ∈ Icc 0 L, ∀ d ∈ Ioo 0 δ, |ψ (f.chart s d)| ≤ C*d := by
  obtain ⟨N,hN,hg⟩ := T.curvature_upper
  obtain ⟨B,hB,hb⟩ := T.potential K hK
  have ht : Tendsto (fun ρ : ℝ => ρ*N) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const N).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨2*(K+B+1),by positivity,?_⟩
  filter_upwards [hb,ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    Ioo_mem_nhdsGT T.depth] with ρ h hρ hr
  intro p ψ hp hs s hs₀ d hd
  have he := h p ψ hp hs.twice hs.zero (fun x hx => by rw [hs.source x hx])
  refine abs_le.mpr ⟨neg_le.mp ?_,T.near_wall_upper hB hg hρ.le hr.2.le hp hs.twice hs.zero
    (fun x hx => by rw [hs.source x hx]; exact neg_abs_le _)
    (fun x hx => (le_abs_self _).trans (he x hx)) hs₀ hd⟩
  exact T.near_wall_upper hB hg hρ.le hr.2.le hp hs.twice.negate
    (fun x hx => by simp [hs.zero x hx])
    (fun x hx => by rw [laplace_neg,hs.source x hx,neg_le_neg_iff]; exact le_abs_self _)
    (fun x hx => (neg_le_abs _).trans (he x hx)) hs₀ hd

end Tube
end SingleControl.Pulse.Cartesian
