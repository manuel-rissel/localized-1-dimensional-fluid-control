module
public import SingleControl.UniformReturnSchedule

/-! Kinetic tracking of one accelerated Euler leg, including a source
depending on time. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}

def Prepared (dom : Domain Ω Γ) (K l h c : ℝ) (N : C(J,ℝ)) (Y : Motion Ω)
    (Z : Curve Ω J) (s t : ℝ) : Prop :=
  ∀ u ∈ Icc s t, ∀ i,
    penalty dom K l h (Z.q (u,i)) < 1 ∧
    ‖defect (N i) (Y.q u) (Z.q (u,i)) (Z.r (u,i)) + h • drift (N i) (Z.q (u,i))‖ < c

theorem prepare (K l : ℝ) (hz : Accurate dom N Y Z s t c) :
    ∀ᶠ h : ℝ in 𝓝 0, Prepared dom K l h c N Y Z s t := by
  let I := Icc s t ×ˢ (univ : Set J)
  have hi : IsCompact I := isCompact_Icc.prod isCompact_univ
  have hy : Continuous (fun x : ℝ × ℝ × J => Y.q x.2.1) := Y.cont.comp continuous_snd.fst
  have hq : Continuous (fun x : ℝ × ℝ × J => Z.q x.2) := Z.cont.comp continuous_snd
  have hn : Continuous (fun x : ℝ × ℝ × J => N x.2.2) := N.continuous.comp continuous_snd.snd
  have h₁ := uniform_lt hi (m := 1)
    (f := fun d x => penalty dom K l d (Z.q x))
    (continuous_fst.mul (continuous_const.mul
      (((reconstruction dom.curl_bijective).continuous.comp hq.fst).norm.pow 2)))
    (by intro x _; simp only [penalty,zero_mul,zero_lt_one])
  have h₂ := uniform_lt hi (m := c) (f := fun d x =>
    ‖defect (N x.2) (Y.q x.1) (Z.q x) (Z.r x) + d • drift (N x.2) (Z.q x)‖)
    (by
      have hd : Continuous (fun x : ℝ × ℝ × J =>
          defect (N x.2.2) (Y.q x.2.1) (Z.q x.2) (Z.r x.2)) :=
        ((hn.smul hy.snd.snd.snd).sub ((hy.snd.snd.fst.clm_apply hq.fst).add
          (hq.snd.snd.fst.clm_apply hy.fst))).sub (Z.slope.comp continuous_snd)
      exact (hd.add (continuous_fst.smul ((hn.smul hq.snd.snd.snd).sub
        (hq.snd.snd.fst.clm_apply hq.fst)))).norm)
    (by
      intro x hx
      rw [zero_smul,add_zero]
      exact (hz _ hx.1 _).2)
  filter_upwards [h₁,h₂] with d hd he u hu i
  exact ⟨hd (u,i) ⟨hu,mem_univ _⟩,he (u,i) ⟨hu,mem_univ _⟩⟩

def high (dom : Domain Ω Γ) (j : Labels Ω l L R T J) (Y : Motion Ω) (Z : Curve Ω J)
    (h u : ℝ) : Family Ω l L R T :=
  fun α q x => target dom j Z u α q x + h⁻¹ • view dom (Y.q u)

def initialSpace (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ) :=
  (translations dom w hl L R T).comap (energy Ω).toLinearMap

theorem leg (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (hh : 0 < h) (h₀ : 0 ≤ H₀) (ha : 0 ≤ a) (hb : b ≤ T)
    (hst : s ≤ t) (he : b-a = (t-s)*h)
    (hB : IsCompact B) (hM : 0 < M) (hj : Matches j N B M) (hn : ∀ i, l ≤ N i)
    (hy : Energy.Along dom (initialSpace dom w hl L R T) Y s t)
    (hz : Accurate dom N Y Z s t c)
    (hg : ∀ u ∈ Icc s t, Dominated dom k H₀ (Y.q u))
    (hr : Prepared dom K l h c N Y Z s t) :
    Moves (clock dom w hl L R T) B M a b (high dom j Y Z h s) (high dom j Y Z h t)
      (expense h H₀ a b) (charge h (residualCost dom h c) a b) := by
  have hab : a ≤ b := sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hst) hh.le)
  let f := Passage.clock h a s
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u =>
    (clock_deriv h a s u).continuousAt
  have htime (u) (hu : u ∈ Icc a b) : f u ∈ Icc s t := by
    unfold f Passage.clock
    exact ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu.1) hh.le),
      (le_sub_iff_add_le'.mp ((div_le_iff₀ hh).mpr (by rw [← he]; linarith [hu.2])))⟩
  let p := run Y Z h a s
  have hi (u v) (hu : f u = v) : target dom j p u = high dom j Y Z h v := by
    subst v
    funext α q x
    change view dom (h⁻¹ • Y.q (f u) + Z.q (f u,j α q x)) = _
    rw [view_add,view_smul,add_comm]
    rfl
  rw [← hi a s (by simp [f,Passage.clock]),← hi b t (by
    unfold f Passage.clock
    rw [he,mul_div_cancel_right₀ _ hh.ne',add_sub_cancel])]
  apply schedule dom k hl hh h₀ ha hab hb hB hM hj hn
    (P := fun u => Y.q (f u)) (Z.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd))
    (fun _ _ _ => rfl)
  · intro u hu i
    exact (valid dom).add_mem ((valid dom).smul_mem _ (hy _ (htime u hu)).1)
      (hz _ (htime u hu) i).1
  · exact fun u hu => hg _ (htime u hu)
  · exact fun u hu i => (hr _ (htime u hu) i).1
  intro u hu
  obtain ⟨D,hD,hjump,hder⟩ := (hy _ (htime u hu)).2
  refine ⟨⟨(h⁻¹*h⁻¹) • D,(valid dom).smul_mem _ hD,?_⟩,?_⟩
  · rw [view_smul]
    exact (translations dom w hl L R T).smul_mem _ hjump
  intro i
  change ‖h • (drift (N i) (h⁻¹ • Y.q (f u) + Z.q (f u,i)) -
    (h⁻¹ • (h⁻¹ • Y.r (f u) + Z.r (f u,i)) - (h⁻¹ * h⁻¹) • D.1))‖ < c
  unfold selfAdvection at hder
  rw [hder, run_residual (N i) hh]
  exact (hr _ (htime u hu) i).2

end Bounded
end SingleControl.UniformReturn
