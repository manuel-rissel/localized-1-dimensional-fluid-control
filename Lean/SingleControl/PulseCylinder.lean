module

public import SingleControl.PulseComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A parabolic estimate on a periodic collar

The independent variables are the scaled time, wall arclength, and scaled
inward depth. A complete set of partial derivatives witnesses the equation.
There is no uniform ellipticity assumption on the tangential coefficient.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set MeasureTheory Filter Topology Real

abbrev Field := ℝ → ℝ → ℝ → ℝ

def box (D : ℝ) : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ univ ×ˢ Icc 0 D

def Valid (D L : ℝ) (u : Field) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) (box D) ∧
  ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc 0 D, Function.Periodic (fun s => u t s z) L

structure Jet (u : Field) (D t s z : ℝ) where
  time : ℝ
  tangent : ℝ → ℝ
  normal : ℝ → ℝ
  ss : ℝ
  zz : ℝ
  dt : HasDerivAt (fun v => u v s z) time t
  ds : ∀ v, HasDerivAt (fun y => u t y z) (tangent v) v
  dz : ∀ v ∈ Ioo 0 D, HasDerivAt (u t s) (normal v) v
  dss : HasDerivAt tangent ss s
  dzz : HasDerivAt normal zz z

variable {u v : Field} {D L t s z : ℝ}

def Jet.res (j : Jet u D t s z) (α β γ : ℝ) : ℝ :=
  j.time - j.zz - α*j.ss - β*j.tangent s - γ*j.normal z

def Jet.sub (j : Jet u D t s z) (k : Jet v D t s z) :
    Jet (fun a b c => u a b c - v a b c) D t s z where
  time := j.time - k.time
  tangent := j.tangent - k.tangent
  normal := j.normal - k.normal
  ss := j.ss - k.ss
  zz := j.zz - k.zz
  dt := j.dt.sub k.dt
  ds x := (j.ds x).sub (k.ds x)
  dz x hx := (j.dz x hx).sub (k.dz x hx)
  dss := j.dss.sub k.dss
  dzz := j.dzz.sub k.dzz

lemma Jet.sub_res (j : Jet u D t s z) (k : Jet v D t s z) (α β γ : ℝ) :
    (j.sub k).res α β γ = j.res α β γ - k.res α β γ := by
  simp only [res,sub,Pi.sub_apply]
  ring

def Jet.restrict (j : Jet u D t s z) {E : ℝ} (h : E ≤ D) : Jet u E t s z :=
  { j with dz := fun x hx => j.dz x ⟨hx.1,hx.2.trans_le h⟩ }

lemma Valid.sub (h : Valid D L u) (k : Valid D L v) :
    Valid D L (fun a b c => u a b c - v a b c) :=
  ⟨h.1.sub k.1,fun a ha c hc => (h.2 a ha c hc).sub (k.2 a ha c hc)⟩

lemma Valid.restrict (h : Valid D L u) {E : ℝ} (he : E ≤ D) : Valid E L u := by
  refine ⟨h.1.mono ?_, fun a ha c hc => h.2 a ha c ⟨hc.1,hc.2.trans he⟩⟩
  exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans he⟩

private lemma tangential_max {f g : ℝ → ℝ} {a : ℝ}
    (hm : ∀ y : ℝ, f y ≤ f s) (hd : ∀ v, HasDerivAt f (g v) v)
    (hdd : HasDerivAt g a s) : g s = 0 ∧ a ≤ 0 := by
  let F := fun v => f (s-1+v)
  let G := fun v => g (s-1+v)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have he : s-1+1 = s := by ring
  have hm' : IsMaxOn F (Icc 0 2) 1 := by
    intro y _
    change f (s-1+y) ≤ f (s-1+1)
    rw [he]
    exact hm _
  have h₁ : ∀ v, HasDerivAt F (G v) v := by
    intro v
    simpa using! (hd (s-1+v)).comp v ((hasDerivAt_id' v).const_add (s-1))
  have h₂ : HasDerivAt G a 1 := by
    have h : HasDerivAt g a (s-1+1) := by rw [he]; exact hdd
    simpa using! h.comp 1 ((hasDerivAt_id' (1:ℝ)).const_add (s-1))
  simpa only [G,he] using second_max ⟨zero_lt_one,one_lt_two⟩ hm'
    (hc.comp (continuous_const.add continuous_id)) (fun v _ => h₁ v) h₂

private lemma normal_max {f g : ℝ → ℝ} {a : ℝ} (hz : z ∈ Ioo 0 D)
    (hm : IsMaxOn f (Icc 0 D) z) (hd : ∀ v ∈ Ioo 0 D, HasDerivAt f (g v) v)
    (hdd : HasDerivAt g a z) : g z = 0 ∧ a ≤ 0 := by
  have hg := (hm.isLocalMax (Icc_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero (hd z hz)
  refine ⟨hg,le_of_not_gt fun hp => ?_⟩
  have h₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hdd).2.eventually (lt_mem_nhds hp)
  obtain ⟨x,hx,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem h₁ (Ioo_mem_nhdsGT hz.2))
  have hxD := (hsub (right_mem_Ioc.mpr hx.out)).2.2
  have hc : ContinuousOn f (Icc z x) := fun y hy =>
    (hd y ⟨hz.1.trans_le hy.1,hy.2.trans_lt hxD⟩).continuousAt.continuousWithinAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g hx.out hc
    (fun y hy => hd y ⟨hz.1.trans hy.1,hy.2.trans hxD⟩)
  have hs : 0 < slope g z y := (hsub (Ioo_subset_Ioc_self hy)).1
  rw [slope_def_field,hg,sub_zero,he] at hs
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ⟨hz.1.le.trans hx.out.le,hxD.le⟩))
      (sub_nonneg.mpr hx.out.le)) (sub_nonneg.mpr hy.1.le))) hs

/-- A bound on the residual controls the excess over the parabolic boundary. -/
theorem upper {B C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hc : Valid D L u)
    (hi : ∀ x, ∀ y ∈ Icc 0 D, u 0 x y ≤ B)
    (hw : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, u q x 0 ≤ B)
    (ho : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, u q x D ≤ B)
    (hp : ∀ q ∈ Ioo (0:ℝ) 1, ∀ x, ∀ y ∈ Ioo 0 D, ∃ j : Jet u D q x y,
      ∃ α β γ : ℝ, 0 ≤ α ∧ j.res α β γ ≤ C)
    (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hz : z ∈ Icc 0 D) :
    u t s z ≤ B + C * t := by
  have per (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (x y : ℝ) (hy : y ∈ Icc 0 D) :
      u q (toIcoMod hL 0 x) y = u q x y := by
    have hh := (hc.2 q hq y hy).zsmul (toIcoDiv hL 0 x) (toIcoMod hL 0 x)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hh
    exact hh.symm
  have hi' : ∀ v ∈ Ioo (0:ℝ) 1, u v s z ≤ B + C * v := by
    intro v hv
    by_contra! hpos
    let ε := (u v s z - (B + C*v))/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hpos)
    let f := fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2 - (C+ε)*p.1
    let K := Icc 0 v ×ˢ Icc 0 L ×ˢ Icc 0 D
    have hfk : ContinuousOn f K := (hc.1.sub
      (continuous_const.mul continuous_fst).continuousOn).mono fun p h =>
        ⟨⟨h.1.1,h.1.2.trans hv.2.le⟩,mem_univ _,h.2.2⟩
    have hmem : (v,toIcoMod hL 0 s,z) ∈ K :=
      ⟨⟨hv.1.le,le_rfl⟩,Ico_subset_Icc_self (toIcoMod_mem_Ico' hL s),hz⟩
    obtain ⟨⟨q,x,y⟩,⟨hq,hx,hy⟩,hm⟩ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
        ⟨_,hmem⟩ hfk
    change q ∈ Icc 0 v at hq
    change y ∈ Icc 0 D at hy
    have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans hv.2.le⟩
    have hh : B < u q x y := by
      have h : u v (toIcoMod hL 0 s) z - (C+ε)*v ≤ u q x y - (C+ε)*q := hm hmem
      rw [per _ (Ioo_subset_Icc_self hv) _ _ hz] at h
      have h₁ := mul_le_of_le_one_right hε.le hv.2.le
      have h₂ := mul_nonneg (add_nonneg hC hε.le) hq.1
      unfold ε at *
      linarith
    have hq₀ : q ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne hq.1 (fun h => by rw [← h] at hh; exact hh.not_ge (hi x y hy)),
        hq.2.trans_lt hv.2⟩
    have hy₀ : y ∈ Ioo 0 D :=
      ⟨lt_of_le_of_ne hy.1 (fun h => by rw [← h] at hh; exact hh.not_ge (hw q hq' x)),
        lt_of_le_of_ne hy.2 (fun h => by rw [h] at hh; exact hh.not_ge (ho q hq' x))⟩
    obtain ⟨j,α,β,γ,hα,hj⟩ := hp q hq₀ x y hy₀
    have hmx (w : ℝ) : u q w y ≤ u q x y := by
      rw [← per q hq' w y hy]
      exact (sub_le_sub_iff_right ((C+ε)*q)).mp
        (hm (a := (q,toIcoMod hL 0 w,y)) ⟨hq,Ico_subset_Icc_self
          (toIcoMod_mem_Ico' hL w),hy⟩)
    have hmy : IsMaxOn (u q x) (Icc 0 D) y :=
      fun w hw' => (sub_le_sub_iff_right ((C+ε)*q)).mp (hm (a := (q,x,w)) ⟨hq,hx,hw'⟩)
    obtain ⟨hs₁,hs₂⟩ := tangential_max hmx j.ds j.dss
    obtain ⟨hz₁,hz₂⟩ := normal_max hy₀ hmy j.dz j.dzz
    have htime : 0 ≤ j.time - (C+ε) * 1 :=
      left_time (f := fun w => u w x y - (C+ε)*w) hq₀.1
        (fun w hw' => hm (a := (w,x,y)) ⟨⟨hw'.1,hw'.2.trans hq.2⟩,hx,hy⟩)
        (j.dt.sub ((hasDerivAt_id' q).const_mul (C+ε)))
    rw [Jet.res,hs₁,hz₁] at hj
    linarith [mul_nonpos_of_nonneg_of_nonpos hα hs₂]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,mul_zero,add_zero]
    exact hi _ _ hz
  have hcont : ContinuousOn (fun q => u q s z) (Icc (0:ℝ) 1) :=
    hc.1.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      (fun _ hq => ⟨hq,mem_univ _,hz⟩)
  have hu : Tendsto (fun v => u v s z) (𝓝[<] t) (𝓝 (u t s z)) := by
    refine (hcont t ht).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    filter_upwards [Icc_mem_nhdsLT h] with v hv using ⟨hv.1,hv.2.trans ht.2⟩
  refine le_of_tendsto_of_tendsto hu
    ((show Continuous (fun x => B+C*x) by fun_prop).continuousWithinAt.tendsto) ?_
  filter_upwards [Ioo_mem_nhdsLT h] with v hv using hi' v ⟨hv.1,hv.2.trans_le ht.2⟩

/-- Comparison with an approximate solution of the same equation. -/
theorem compare {B C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hu : Valid D L u)
    (hv : Valid D L v)
    (hi : ∀ x, ∀ y ∈ Icc 0 D, |u 0 x y - v 0 x y| ≤ B)
    (hw : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, |u q x 0 - v q x 0| ≤ B)
    (ho : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, |u q x D - v q x D| ≤ B)
    (hp : ∀ q ∈ Ioo (0:ℝ) 1, ∀ x, ∀ y ∈ Ioo 0 D,
      ∃ j : Jet u D q x y, ∃ k : Jet v D q x y, ∃ α β γ : ℝ, 0 ≤ α ∧
        j.res α β γ = 0 ∧ |k.res α β γ| ≤ C)
    (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hz : z ∈ Icc 0 D) :
    |u t s z - v t s z| ≤ B + C * t := by
  rw [abs_le,neg_le,neg_sub]
  constructor
  · refine upper hL hC (hv.sub hu)
      (fun x y hy => by rw [← neg_sub]; exact (neg_le_abs _).trans (hi _ _ hy))
      (fun q hq x => by rw [← neg_sub]; exact (neg_le_abs _).trans (hw _ hq _))
      (fun q hq x => by rw [← neg_sub]; exact (neg_le_abs _).trans (ho _ hq _))
      ?_ ht s hz
    intro q hq x y hy
    obtain ⟨j,k,α,β,γ,hα,hj,hk⟩ := hp q hq x y hy
    exact ⟨k.sub j,α,β,γ,hα,by rw [Jet.sub_res,hj,sub_zero]; exact (le_abs_self _).trans hk⟩
  · refine upper hL hC (hu.sub hv)
      (fun x y hy => (le_abs_self _).trans (hi _ _ hy))
      (fun q hq x => (le_abs_self _).trans (hw _ hq _))
      (fun q hq x => (le_abs_self _).trans (ho _ hq _))
      ?_ ht s hz
    intro q hq x y hy
    obtain ⟨j,k,α,β,γ,hα,hj,hk⟩ := hp q hq x y hy
    exact ⟨j.sub k,α,β,γ,hα,by rw [Jet.sub_res,hj,zero_sub]; exact (neg_le_abs _).trans hk⟩

end SingleControl.Pulse.Cylinder
