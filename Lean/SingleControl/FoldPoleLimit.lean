module
public import SingleControl.FoldRoom
public import SingleControl.PoleData

/-! # Opposite signs at a pole on the closure of the common component -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {Q : Placement F}
  {z x : Plane} {G : Plane → ℝ}

theorem Room.approach (r : Room Q) (hx : x ∈ closure r.D) : ∃ᶠ y in 𝓝[≠] x, y ∈ r.D := by
  by_cases h : x ∈ r.D
  · exact ((r.openD.eventually_mem h).filter_mono nhdsWithin_le_nhds).frequently
  exact frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp hx).mono
    fun y hy => ⟨hy,fun e => h ((show y = x from e) ▸ hy)⟩)

theorem Move.toward (S : Move) (h : S.act x = z) :
    Tendsto S.act (𝓝[≠] x) (𝓝[≠] z) := by
  subst z
  refine tendsto_nhdsWithin_iff.mpr ⟨(S.cont.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
  exact (eventually_mem_nhdsWithin).mono fun _ hy he => hy (S.inj he)

theorem Move.punctured (S : Move) (z x : Plane) :
    ∀ᶠ y in 𝓝[≠] x, S.act y ≠ z := by
  by_cases h : S.act x = z
  · exact (S.toward h).eventually eventually_mem_nhdsWithin
  exact (S.cont.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem Move.bound (S : Move) (hG : Pole.Green Ω z G) (x : Plane) (e : ℝ)
    (he : S.act x = z → e = 1) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝[≠] x, b ≤ e * G (S.act y) := by
  by_cases h : S.act x = z
  · rw [he h]
    refine ⟨0,?_⟩
    simpa only [Function.comp_apply,one_mul] using
      (hG.pole.comp (S.toward h)).eventually (eventually_ge_atTop (0:ℝ))
  have hc := hG.smooth.continuousOn.continuousAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show S.act x ∈ {z}ᶜ from h))
  have ht : ContinuousAt (fun y => e * G (S.act y)) x :=
    continuousAt_const.mul (hc.comp S.cont.continuousAt)
  obtain ⟨b,hb⟩ := exists_lt (e * G (S.act x))
  exact ⟨b,((ht.eventually (lt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds).mono
    fun _ h => le_of_lt h⟩

theorem coincident (r : Room Q) (hG : Pole.Green Ω z G)
    (h : ∀ y ∈ r.D, (∀ j, (Q.S j).act y ≠ z) → ∑ j, F.e j * G ((Q.S j).act y) = 0)
    (hx : x ∈ closure r.D) (i : ι) (hi : (Q.S i).act x = z) :
    ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = z := by
  classical
  by_contra hn
  have hs : F.e i * F.e i = 1 := by
    rcases F.orient i with h'|h' <;> simp [h']
  have he (j : ι) (hj : (Q.S j).act x = z) : F.e i * F.e j = 1 := by
    have h' : F.e j = F.e i := by_contra fun h => hn ⟨j,h,hj⟩
    rwa [h']
  choose b hb using fun j => (Q.S j).bound hG x _ (he j)
  let A := Finset.univ.erase i
  have hu := (hG.pole.comp ((Q.S i).toward hi)).eventually
    (eventually_gt_atTop (-(∑ j ∈ A, b j)))
  have hv : ∀ᶠ y in 𝓝[≠] x, ∀ j, (Q.S j).act y ≠ z :=
    eventually_all.mpr fun j => (Q.S j).punctured z x
  obtain ⟨y,hy,h₁,h₂,h₃⟩ :=
    ((r.approach hx).and_eventually (hu.and (hv.and (eventually_all.mpr hb)))).exists
  have hh : 0 < (∑ j ∈ A, b j) + G ((Q.S i).act y) := by
    simpa only [add_comm,Function.comp_apply] using neg_lt_iff_pos_add.mp h₁
  have hz := congrArg (F.e i * ·) (h y hy h₂)
  simp only [Finset.mul_sum,← mul_assoc,mul_zero] at hz
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),hs,one_mul] at hz
  exact (lt_irrefl (0:ℝ)) (hh.trans_le
    ((add_le_add_left (Finset.sum_le_sum (s := A) (fun j _ => h₃ j)) _).trans hz.le))

end SingleControl.Fold
