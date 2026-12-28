module
public import SingleControl.AlongWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Propagation of the local bounded term with unit cost for the energy error -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ E A : Set Plane} {b ν δ κ B M ε : ℝ} {F : ℝ → H Ω}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω} {f g : Plane → ℝ} {x u : Scalar Ω}
local notation "μ" => volume.restrict Ω


variable {L q d η α N : ℝ} {V : ℝ → Plane → Vec} {e : ℝ → ℝ}

/-- Local information at the entrance of a comparison tube and at its wall contacts. -/
def Guides (Ω E A : Set Plane) (f g : Plane → ℝ) (V : ℝ → Plane → Vec)
    (D : Drift Ω) (L M q η : ℝ) : Prop :=
  ∀ x ∈ Ω, x ∈ A → |g x| ≤ M ∧ ∃ (a : ℝ → Plane) (e : ℝ → ℝ),
    a 1 = x ∧ Curve a V ∧ Along D a V e L ∧ accumulated e 1 ≤ arcWeight L * q ∧
    (∀ y ∈ Ω, dist y (a 0) < q → y ∈ E ∧ |f y - g x| ≤ η) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ frontier Ω, dist y (a t) < q → |g x| ≤ η)

theorem along_bound (dom : Domain Ω Γ) (hk : 0 < κ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hL : 0 ≤ L) (hq : 0 < q) (hr : Room κ L q d)
    (h : Guides Ω E A f g V D L M q η)
    (hp : WallPath κ 1 D z G (fun _ _ => 0)) (hm : ∀ᵐ y ∂μ, |z 0 y| ≤ M)
    (hi : ∀ᵐ y ∂μ, y ∈ E → |z 0 y - f y| ≤ ε) :
    (∀ᵐ y ∂μ, |z 1 y| ≤ M) ∧
    ∀ᵐ y ∂μ, y ∈ A → |z 1 y - g y| ≤ ε + η + 2*M*Real.exp (-d) := by
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ _ ∈ frontier Ω, |(0:ℝ)| ≤ M := by
    intro _ _ _ _
    simpa using hM
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  exact ⟨hp.bound_abs dom hk.le hm ((ae_restrict_mem measurableSet_Icc).mono hb) ht, by
    filter_upwards [hp.compare dom hk hM hm hb ht,ae_restrict_mem dom.isOpen.measurableSet]
      with x hx hxΩ
    intro hA
    obtain ⟨hM',a,e,ha,hc,hd,he,h₀,hb'⟩ := h x hxΩ hA
    apply hx _ _ _ hM' (add_nonneg hε hη)
    have h₁ : ∀ᵐ y ∂μ, dist y (a 0) < q → |z 0 y - g x| ≤ ε + η := by
      filter_upwards [hi,ae_restrict_mem dom.isOpen.measurableSet] with y hy hyΩ
      intro hy'
      obtain ⟨hyE,hyf⟩ := h₀ y hyΩ hy'
      exact (abs_sub_le _ _ _).trans (add_le_add (hy hyE) hyf)
    have hw := hd.window hc hL hq hk hr he h₁
      (fun t ht y hy ht' => (hb' t ht y hy ht').trans (le_add_of_nonneg_left hε))
    rwa [ha] at hw⟩


theorem Tracks.advance (dom : Domain Ω Γ)
    (hν : 0 < ν) (hδ : 0 < δ) (hb : 0 ≤ b-δ*1) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hz : WeakDirichlet ν b 1 δ F D z G) (hx : Tracks E (z 0) f B M ε)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hL : 0 ≤ L) (hq : 0 < q) (hr : Room (δ*ν) L q d)
    (h : Guides Ω E A f g V D L M q η)
    (hw : ∀ᵐ y ∂μ, |u y| ≤ N) (ha : ∀ᵐ y ∂μ, y ∈ A → |u y| ≤ α) :
    Tracks A (z 1 + u) g (B + Real.sqrt (Cut.tail ν b δ F)) (M + N)
      (ε + η + 2*M*Real.exp (-d) + α) := by
  obtain ⟨w,hB,hm,hi⟩ := hx
  obtain ⟨p,W,hp,h₀,he⟩ := bulk dom hν hδ hb hf hz w
  obtain ⟨hm',hi'⟩ := along_bound dom (mul_pos hδ hν)
    hM hε hη hL hq hr h hp (by rw [h₀]; exact hm) (by rw [h₀]; exact hi)
  refine ⟨p 1 + u,?_,?_,?_⟩
  · rw [add_sub_add_right_eq_sub]
    exact he.trans (add_le_add hB le_rfl)
  · filter_upwards [Lp.coeFn_add (p 1) u,hm',hw] with y hy hy' hw'
    rw [hy,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add hy' hw')
  · filter_upwards [Lp.coeFn_add (p 1) u,hi',ha] with y hy hy' ha'
    intro hA
    rw [hy,Pi.add_apply,add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (hy' hA) (ha' hA))

end SingleControl.Reversal
