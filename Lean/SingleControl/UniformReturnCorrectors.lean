module
public import SingleControl.UniformReturnPhysical
public import SingleControl.EnergyForce

/-! Comparison correctors depend on the uncertain viscosity. The control
does not. Solve at viscosity one with terminal input divided by viscosity,
then multiply the comparison curve by viscosity. -/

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

def Accurate (dom : Domain Ω Γ) (N : C(J,ℝ)) (Y : Motion Ω) (Z : Curve Ω J)
    (s t c : ℝ) : Prop :=
  ∀ u ∈ Icc s t, ∀ j, Z.q (u,j) ∈ valid dom ∧
    ‖defect (N j) (Y.q u) (Z.q (u,j)) (Z.r (u,j))‖ < c

omit [CompactSpace J] in
theorem Accurate.backward (hz : Accurate dom N Y Z 0 S c) :
    Accurate dom N (Y.backward S) (Z.backward S) 0 S c := by
  intro t ht j
  obtain ⟨hv,he⟩ := hz (S-t) (reflect_time ht) j
  refine ⟨hv,?_⟩
  change ‖defect (N j) (-Y.q (S-t)) (Z.q (S-t,j)) (-Z.r (S-t,j))‖ < c
  rwa [defect_neg,norm_neg]

omit [CompactSpace J] in
theorem Accurate.mono {s' t' : ℝ} (hz : Accurate dom N Y Z s t c) (hs : s ≤ s')
    (ht : t' ≤ t) : Accurate dom N Y Z s' t' c :=
  fun _ hu => hz _ (Icc_subset_Icc hs ht hu)

def scaleCorrector (N : C(J,ℝ)) (Z : Curve Ω J) : Curve Ω J where
  q p := N p.2 • Z.q p
  r p := N p.2 • Z.r p
  cont := (N.continuous.comp continuous_snd).smul Z.cont
  slope := (N.continuous.comp continuous_snd).smul Z.slope
  deriv t j := (Z.deriv t j).const_smul (N j)

theorem defect_scaled (ν : ℝ) (Y Z : Data Ω) (r : Scalar Ω) :
    defect ν Y (ν • Z) (ν • r) = ν • defect 1 Y Z r := by
  simp only [defect,linearized,Prod.smul_fst,Prod.smul_snd,map_smul,
    smul_apply,one_smul,smul_sub,smul_add]

theorem scaled_error (N : C(J,ℝ)) (_hδ : 0 < δ) (_hc : 0 < c)
    (j : J) (v : Scalar Ω) (hv : ‖v‖ ≤ min (δ/2) (c/2) / (‖N‖+1)) :
    ‖N j • v‖ ≤ δ/2 ∧ ‖N j • v‖ ≤ c/2 := by
  rw [← le_min_iff,norm_smul]
  calc
    _ ≤ (‖N‖ + 1) * (min (δ/2) (c/2) / (‖N‖+1)) :=
      mul_le_mul ((N.norm_coe_le_norm j).trans (le_add_of_nonneg_right zero_le_one))
        hv (norm_nonneg _) (by positivity)
    _ = _ := mul_div_cancel₀ _ (by positivity)

theorem correctors (hp : Rich dom Y S) (hs : s ∈ Icc 0 S)
    (hr : Response dom Y s S x y) (N A : C(J,ℝ)) (hn : ∀ j, 0 < N j)
    {f : J → Scalar Ω} (hf : Continuous f) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ Z Z' : Curve Ω J, Accurate dom N Y Z 0 S c ∧ Accurate dom N Y Z' s S c ∧
      (∀ j, dist (f j) (Z.q (S,j)).1 ≤ δ) ∧
      (∀ j, dist ((Z.q (s,j)).1 + A j • curl Ω x) (Z'.q (s,j)).1 ≤ δ) ∧
      (∀ j, dist (Z'.q (S,j)).1 (f j + A j • curl Ω y) ≤ δ) := by
  let e := fun W : C(J,ℝ) => min (δ/2) (c/2/2) / (‖W‖+1)
  have he (W : C(J,ℝ)) : 0 < e W := by unfold e; positivity
  obtain ⟨V,hv,h₀,h₁⟩ := hr (e A) (he A)
  obtain ⟨P,hP,hl⟩ := hp.approximate (hs.1.trans hs.2) 1
    ((N.continuous.inv₀ (fun j => (hn j).ne')).smul hf) (he N) (he N)
  let Z := scaleCorrector N P
  have hz (t : ℝ) (ht : t ∈ Icc 0 S) (j : J) : Z.q (t,j) ∈ valid dom ∧
      ‖defect (N j) (Y.q t) (Z.q (t,j)) (Z.r (t,j))‖ ≤ c/2 := by
    obtain ⟨hg,hd⟩ := hP t ht j
    refine ⟨(valid dom).smul_mem _ hg,?_⟩
    dsimp only [Z,scaleCorrector]
    rw [defect_scaled]
    exact (scaled_error N hδ (half_pos hc) j _ hd.le).2.trans (half_le_self (half_pos hc).le)
  have ht (j : J) : dist (Z.q (S,j)).1 (f j) ≤ δ/2 := by
    have hl' := hl j
    rw [dist_eq_norm] at hl'
    have hb := (scaled_error N hδ (half_pos hc) j _ hl').1
    change ‖N j • ((P.q (S,j)).1 - (N j)⁻¹ • f j)‖ ≤ _ at hb
    rw [smul_sub,smul_inv_smul₀ (hn j).ne'] at hb
    rw [dist_eq_norm]
    exact hb
  refine ⟨Z,plus Z (scaleFamily A V),?_,?_,?_,?_,?_⟩
  · exact fun t ht j => ⟨(hz t ht j).1,(hz t ht j).2.trans_lt (half_lt_self hc)⟩
  · intro t ht j
    obtain ⟨hg,hg'⟩ := hz t (Icc_subset_Icc_left hs.1 ht) j
    refine ⟨(valid dom).add_mem hg ((valid dom).smul_mem _ (hv t ht).1),?_⟩
    dsimp only [plus,scaleFamily]
    rw [defect_add_smul]
    have he' := (scaled_error A hδ (half_pos hc) j _ (hv t ht).2.le).2
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hg'
      (he'.trans_lt (half_lt_self (half_pos hc)))).trans_eq (add_halves _))
  · intro j
    rw [dist_comm]
    exact (ht j).trans (half_le_self hδ.le)
  · intro j
    change dist (_ + _) ((Z.q (s,j)).1 + A j • (V.q s).1) ≤ _
    rw [dist_add_left,dist_comm,dist_eq_norm,← smul_sub]
    rw [dist_eq_norm] at h₀
    exact (scaled_error A hδ (half_pos hc) j _ h₀).1.trans (half_le_self hδ.le)
  · intro j
    change dist ((Z.q (S,j)).1 + A j • (V.q S).1) (_ + _) ≤ _
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_eq_norm (A j • _),← smul_sub]
    rw [dist_eq_norm] at h₁
    exact (add_le_add (ht j) (scaled_error A hδ (half_pos hc) j _ h₁).1).trans_eq (add_halves _)

end Bounded
end SingleControl.UniformReturn
