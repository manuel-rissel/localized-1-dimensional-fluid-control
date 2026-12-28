module
public import SingleControl.ResetEvolutionSafe

/-! # A common schedule with errors in operation time and velocity -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {D : Set (Data Ω b)} {ε η : ℝ} {n : ℕ} {A : Set (Update Ω)} {p : Data Ω b}

/-- The update at the start of step k can take time s. It leaves a
state x close in the velocity norm to its specified output. The free
part still ends on the prescribed grid, with the original body force. -/
def Timed (ν a δ η : ℝ) (J : ℕ → Update Ω) (p : Data Ω b) : ℕ → Scalar Ω → Prop
  | 0, q => Gap ν a (⇑p.2) p.1 q
  | k+1, q => ∃ r, Timed ν a δ η J p k r ∧ ∃ x : Solenoidal Ω, ‖x-J k r‖ < η ∧
      ∃ s ∈ Ico 0 η, Gap ν (δ-s) (fun t => p.2 (a+(k*δ+(s+t)))) x q

theorem Timed.mono {J K : ℕ → Update Ω} {ρ : ℝ}
    (h : Timed ν a δ η J p n q) (hj : ∀ i < n, J i = K i) (hr : η ≤ ρ) :
    Timed ν a δ ρ K p n q := by
  induction n generalizing q with
  | zero => exact h
  | succ k ih =>
    obtain ⟨r,ht,x,hx,s,hs,hq⟩ := h
    rw [hj _ (Nat.lt_succ_self k)] at hx
    exact ⟨r,ih ht (fun i hi => hj _ (Nat.lt_succ_of_lt hi)),x,hx.trans_le hr,s,
      ⟨hs.1,hs.2.trans_le hr⟩,hq⟩

theorem safe_on_grid (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ) (ha : 0 < a)
    (hε : 0 < ε) (hc : IsCompact D) {Z W : C(Data Ω b, Scalar Ω)} {J : Update Ω}
    (ht : a + (n*δ+δ) ≤ b)
    (h : ∀ p : Data Ω b, Gap ν δ (fun t => p.2 (a+(n*δ+t))) (J (Z p)) (W p)) :
    ∃ η ∈ Ioo 0 δ, ∀ p ∈ D, ∀ r : Scalar Ω, ‖r-Z p‖ < η →
      ∀ x : Solenoidal Ω, ‖x-J r‖ < η → ∀ s ∈ Ico 0 η,
      ∀ q, Gap ν (δ-s) (fun t => p.2 (a+(n*δ+(s+t)))) x q → ‖q-W p‖ < ε := by
  let L := fun f : Drive Ω b => fun t => f (a+(n*δ+t))
  have ht' : a+n*δ+δ ≤ b := by rwa [add_assoc]
  refine safe_uniform dom hν hd hε (L := L) ?_ ?_ hc h
  · intro f
    have hf := Planar.Interior.Passage.shift_force (by positivity)
      (le_add_of_nonneg_right hd.le) ht' (Lp.memLp f)
    rw [add_sub_cancel_left] at hf
    simpa only [L,add_assoc] using hf
  · intro f g
    change cost (fun t => (⇑f-⇑g) (a+(n*δ+t))) 0 δ ≤ _
    have he : (fun t => (⇑f-⇑g) (a+(n*δ+t))) = fun t => (⇑f-⇑g) (a+n*δ+t) :=
      by simp only [add_assoc]
    rw [he,cost_shift _ (a+n*δ) hd.le,add_zero]
    exact (cost_mono (Ioo_subset_Ioo (by positivity) ht')
      ((Lp.memLp f).sub (Lp.memLp g))).trans_eq (force_difference f g)

/-- Choose error tolerances backwards for one fixed schedule. The
response is then close for every admissible choice of shorter gaps and
every velocity error at the preceding operations. -/
theorem Schedule.timed {dom : Domain Ω Γ} {Z : C(Data Ω b, Scalar Ω)}
    (h : Schedule dom ν a δ A n Z) (hν : 0 < ν) (ha : 0 < a) (hd : 0 < δ)
    (ht : a + n*δ ≤ b) (hc : IsCompact D) (hε : 0 < ε) :
    ∃ η ∈ Ioo 0 δ, ∃ J : ℕ → Update Ω,
      (∀ k < n, if k = 0 then J k = recover dom else J k ∈ A) ∧
      ∀ p ∈ D, (∀ d > 0, Timed ν a δ d J p n (Z p)) ∧
        ∀ q, Timed ν a δ η J p n q → ‖q-Z p‖ < ε := by
  induction h generalizing ε with
  | initial Z hZ =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht
    refine ⟨δ/2,⟨half_pos hd,half_lt_self hd⟩,fun _ => recover dom,by simp,?_⟩
    intro p _
    refine ⟨fun _ _ => hZ p,fun q hq => ?_⟩
    have hf := (Lp.memLp p.2).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht))
    rw [Gap.unique hq (hZ p) dom hν ha hf,sub_self,norm_zero]
    exact hε
  | @next k Z prior U hU W hW ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    obtain ⟨ρ,hρ,h⟩ := safe_on_grid dom hν hd ha hε hc ht hW
    obtain ⟨τ,hτ,J,hJ,h'⟩ := ih (by linarith) hρ.1
    let K := Function.update J k U
    have hk : ∀ i < k, J i = K i := fun i hi => (Function.update_of_ne hi.ne U J).symm
    have hu : K k = U := Function.update_self _ _ _
    let η := min ρ τ
    have hη : 0 < η := lt_min hρ.1 hτ.1
    refine ⟨η,⟨hη,(min_le_left _ _).trans_lt hρ.2⟩,K,?_,?_⟩
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · rw [← hk i hi]
        exact hJ i hi
      · rw [hu]
        exact hU
    · intro p hp
      constructor
      · intro d hd'
        exact ⟨Z p,((h' p hp).1 d hd').mono hk le_rfl,
          U (Z p),by rw [hu,sub_self,norm_zero]; exact hd',0,⟨le_rfl,hd'⟩,
          by simpa only [zero_add,sub_zero] using hW p⟩
      · rintro q ⟨r,hr,x,hx,s,hs,hq⟩
        rw [hu] at hx
        have hr' := hr.mono (fun i hi => (hk i hi).symm) (show η ≤ τ from min_le_right _ _)
        exact h p hp r ((h' p hp).2 r hr') x (hx.trans_le (min_le_left _ _))
          s ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩ q hq

/-- Uniform reset by spatial transfers allowing errors from replacing a
jump by a short positive-time operation. The operation consumes the
first part of the corresponding gap and the final time is unchanged. -/
theorem timed_motion_reset (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    {M : Set (Plane → Plane)} (hi : id ∈ M) (hm : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M)
    (ht : ∀ η > 0, Nonempty (Grid.Tiling (volume.restrict Ω) M η))
    (hc : IsCompact D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ η ∈ Ioo 0 ((b-a)/(n:ℝ)), ∃ J : ℕ → Update Ω,
      (∀ k < n, if k = 0 then J k = recover dom else J k ∈ motions dom M) ∧
      ∀ p ∈ D, (∃ q, Timed ν a ((b-a)/n) η J p n q) ∧
        ∀ q, Timed ν a ((b-a)/n) η J p n q → ‖q‖ < ε := by
  filter_upwards [motion_reset dom hν ha hab hi hm ht hc (half_pos hε)] with n hn
  obtain ⟨hn,Z,h,hZ⟩ := hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd := div_pos (sub_pos.mpr hab) hn'
  have htime : a + (n:ℝ)*((b-a)/n) ≤ b := by rw [mul_div_cancel₀ _ hn'.ne',add_sub_cancel]
  obtain ⟨η,hη,J,hJ,h'⟩ := h.timed hν ha hd htime hc (half_pos hε)
  refine ⟨hn,η,hη,J,hJ,fun p hp => ⟨⟨_,(h' p hp).1 η hη.1⟩,fun q hq => ?_⟩⟩
  exact (norm_le_norm_sub_add q (Z p)).trans_lt
    ((add_lt_add ((h' p hp).2 q hq) (hZ p hp)).trans_eq (add_halves ε))

end SingleControl.Reset
