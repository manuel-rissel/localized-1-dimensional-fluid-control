module
public import SingleControl.LastCutContact
public import Boundary.WindowLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The narrow comparison windows for zero incoming trace -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


variable (g : Switched.Generator Z A)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => g.Φ p.1 p.2))


include hg in
theorem cut_read (dom : Domain Ω Γ) (hZ : ContDiff ℝ ∞ Z) (hL : 0 < L)
    (q : TestSpace Ω) :
    ExactRead 1 (speed Z L) q (fun _ _ _ => 0)
      (fun _ => (last g dom.isOpen L hL.le).operator dom.isOpen q.val) := by
  let p := last g dom.isOpen L hL.le
  let u := timed g L hg
  obtain ⟨C,_,ha⟩ := u.arcs dom (speed_smooth hZ L) zero_lt_one
  have he : ⇑(p.operator dom.isOpen q.val) =ᵐ[μ] p.apply (representative Ω q) :=
    (p.act_ae dom.isOpen q.val).trans (p.congr dom.isOpen (representative_represents q).2.2.2.symm)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,cut_contact g dom hL,he] with x hx htr hk
  let γ := fun t => g.Φ (clock L t-clock L 1) x
  have hγ : Continuous γ :=
    g.joint.continuous.comp (((clock_smooth L).continuous.sub continuous_const).prodMk continuous_const)
  have hfin : γ 1 = x := by simp [γ,g.identity]
  have hstart : γ 0 = p.back x := by simp [γ,p,last,clock_zero,clock_one]
  have hr := ha 1 (right_mem_Icc.mpr zero_le_one) x hx
  have hi : γ 1 ∈ Ω := hfin.symm ▸ hx
  rcases last_wall dom.isOpen zero_lt_one hγ hi htr.1 htr.2 with
    inside | ⟨t,ht,hit,after,r,hr₀,hrt,outside⟩
  · have hi₀ := inside 0 (left_mem_Icc.mpr zero_le_one)
    have hm : x ∈ p.active := (clock_covers g hL.le).mpr inside
    refine ⟨0,C,_,hr 0 (left_mem_Icc.mpr zero_le_one),
      .inl ⟨rfl,⟨γ 0,hi₀,by rw [add_zero]; rfl,?_⟩,?_⟩⟩
    · intro _
      rw [hstart]
      exact hk.trans (indicator_of_mem hm _)
    intro s hs y hy hy'
    have he' : y = γ (0+s) := vectorEquiv.injective hy'
    rw [he',dom.isOpen.frontier_eq] at hy
    exact hy.2 (inside _ ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have hm : x ∉ p.active := by
    intro h
    rw [dom.isOpen.frontier_eq] at hit
    exact hit.2 ((clock_covers g hL.le).mp h t ht)
  refine ⟨r,C,_,hr r ⟨hr₀.1,hr₀.2.trans ht.2⟩, .inr ⟨?_,t-r,⟨by linarith,by linarith [ht.2]⟩,
    γ t,hit,by rw [add_sub_cancel]; rfl,?_,fun _ => hk.trans (indicator_of_notMem hm _)⟩⟩
  · intro y hy hy'
    have he' : y = γ (r+0) := vectorEquiv.injective hy'
    rw [he',add_zero] at hy
    exact outside _ ⟨le_rfl,hrt⟩ hy
  intro s hs y hy hy'
  have he' : y = γ (r+s) := vectorEquiv.injective hy'
  rw [he'] at hy
  rcases lt_trichotomy (r+s) t with hlt | heq | hgt
  · exact False.elim (outside _ ⟨by linarith [hs.1],hlt⟩ (frontier_subset_closure hy))
  · exact ⟨by linarith,by rw [he',heq]⟩
  rw [dom.isOpen.frontier_eq] at hy
  exact False.elim (hy.2 (after _ ⟨hgt,by linarith [hs.2]⟩))

include hg in
theorem cut_windows (dom : Domain Ω Γ) (hZ : ContDiff ℝ ∞ Z) (hL : 0 < L)
    (q : TestSpace Ω) (hν : 0 < ν)
    {D : ℝ → Drift Ω} {e : ℝ → ℝ → ℝ}
    (hd : ∀ᶠ δ in 𝓝[>] 0, NearDrift (D δ) (speed Z L) (e δ) 1 1) :
    TransportWindows ν 1 D (fun _ _ _ => 0) e q
      (fun _ => (last g dom.isOpen L hL.le).operator dom.isOpen q.val) := by
  apply label_windows dom.isOpen _ hν zero_le_one hd
  intro _
  exact exact_labels dom (f := fun (_ : Unit) _ _ => 0) continuous_const (fun _ => ())
    (cut_read g hg dom hZ hL q)

end SingleControl.Cut
