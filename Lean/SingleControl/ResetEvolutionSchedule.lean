module
public import SingleControl.ResetEvolutionRobust

/-! # Choosing common spatial updates in chronological order -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {n k : ℕ} {p : Data Ω b} {D : Set (Data Ω b)} {ε η : ℝ}

theorem Run.congr {dom : Domain Ω Γ} {E E' : Errors Ω n}
    (h : Run dom ν a δ e p E k q)
    (he : ∀ i : Fin n, i.val < k → E i = E' i) : Run dom ν a δ e p E' k q := by
  induction k generalizing q with
  | zero => exact h
  | succ k ih =>
    obtain ⟨hk,r,hr,hq⟩ := h
    rw [he ⟨k,hk⟩ (Nat.lt_succ_self _)] at hq
    exact ⟨hk,r,ih hr (fun _ hi => he _ (Nat.lt_succ_of_lt hi)),hq⟩

abbrev Update (Ω : Set Plane) := C(Scalar Ω, Solenoidal Ω)

def recover (dom : Domain Ω Γ) : Update Ω :=
  ⟨fun q => Free.tangent (reconstruction dom.curl_bijective q),
    ((val Ω).continuous.comp (reconstruction dom.curl_bijective).continuous).subtype_mk _⟩

/-- Every update is fixed before the datum is supplied. The first free
step continues the initial free delay without any spatial operation. -/
inductive Schedule (dom : Domain Ω Γ) (ν a δ : ℝ) (A : Set (Update Ω)) :
    ℕ → C(Data Ω b, Scalar Ω) → Prop
  | initial (Z : C(Data Ω b, Scalar Ω))
      (free : ∀ p : Data Ω b, Gap ν a (⇑p.2) p.1 (Z p)) : Schedule dom ν a δ A 0 Z
  | next {k : ℕ} {Z : C(Data Ω b, Scalar Ω)} (prior : Schedule dom ν a δ A k Z)
      (J : Update Ω) (choice : if k = 0 then J = recover dom else J ∈ A)
      (W : C(Data Ω b, Scalar Ω))
      (free : ∀ p : Data Ω b, Gap ν δ (fun t => p.2 (a+(k*δ+t))) (J (Z p)) (W p)) :
      Schedule dom ν a δ A (k+1) W

/-- Approximate the constant kernel on each particular compact family.
The error after recovering velocity is measured in the energy norm. -/
def Approximates (dom : Domain Ω Γ) (A : Set (Update Ω)) : Prop :=
  ∀ C : Set (Scalar Ω), IsCompact C → ∀ η > 0, ∃ J ∈ A, ∀ q ∈ C,
    ‖J q - recover dom (average (unit dom) q)‖ < η

variable {A : Set (Update Ω)}

theorem choose_update (dom : Domain Ω Γ) (hA : Approximates dom A) (hc : IsCompact D)
    (hη : 0 < η) (k : ℕ) (Z : C(Data Ω b, Scalar Ω)) :
    ∃ J : Update Ω, (if k = 0 then J = recover dom else J ∈ A) ∧
      ∀ p ∈ D, ∃ d : Solenoidal Ω, ‖d‖ < η ∧ restart dom (unit dom) k (Z p) d = J (Z p) := by
  by_cases hk : k = 0
  · exact ⟨recover dom,by simp [hk],fun _ _ => ⟨0,by simpa using hη,by rw [restart,ite_eq_left hk]; rfl⟩⟩
  · obtain ⟨J,hJ,h⟩ := hA _ (hc.image Z.continuous) _ hη
    refine ⟨J,by simpa [hk] using hJ,fun p hp => ⟨_,h _ (mem_image_of_mem Z hp),?_⟩⟩
    rw [restart,ite_eq_right hk]
    exact add_sub_cancel _ _

theorem schedule_exists (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hd : 0 < δ)
    (hA : Approximates dom A) (hc : IsCompact D) (hη : 0 < η) (hk : k ≤ n)
    (ht : a + k * δ ≤ b) :
    ∃ Z : C(Data Ω b, Scalar Ω), Schedule dom ν a δ A k Z ∧ ∀ p ∈ D,
      ∃ E : Errors Ω n, (∀ i, ‖E i‖ < η) ∧ Run dom ν a δ (unit dom) p E k (Z p) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht
    obtain ⟨S,hS⟩ := initial_continuous dom hν ha ht
    exact ⟨S,.initial S hS,fun p _ => ⟨0,fun _ => by simpa using hη,hS p⟩⟩
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    obtain ⟨Z,hZ,hZ'⟩ := ih (Nat.le_of_succ_le hk) (by linarith)
    obtain ⟨J,hJ,hJ'⟩ := choose_update dom hA hc hη k Z
    obtain ⟨S,hS⟩ := shifted_continuous dom hν hd ha.le (by positivity : 0 ≤ (k:ℝ)*δ) ht
    let U := fun p : Data Ω b => (J (Z p),p.2)
    have hU : Continuous U := (J.continuous.comp Z.continuous).prodMk continuous_snd
    let W : C(Data Ω b, Scalar Ω) := ⟨fun p => S (U p),S.continuous.comp hU⟩
    refine ⟨W,.next hZ J hJ W (fun p => hS (U p)),?_⟩
    intro p hp
    obtain ⟨E,hE,hr⟩ := hZ' p hp
    obtain ⟨d,hd',he⟩ := hJ' p hp
    let i : Fin n := ⟨k,hk⟩
    refine ⟨Function.update E i d,?_,hk,Z p,hr.congr ?_,?_⟩
    · intro j
      by_cases h : j = i
      · rw [h,Function.update_self]
        exact hd'
      · rw [Function.update_of_ne h]
        exact hE j
    · intro j hj
      have h : j ≠ i := Fin.ne_of_val_ne hj.ne
      exact (Function.update_of_ne h d E).symm
    · rw [show Function.update E i d (⟨k,hk⟩ : Fin n) = d from Function.update_self _ _ _,he]
      exact hS (U p)

theorem scheduled_reset (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hA : Approximates dom A) (hc : IsCompact D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ Z : C(Data Ω b, Scalar Ω),
      Schedule dom ν a ((b-a)/n) A n Z ∧ ∀ p ∈ D, ‖Z p‖ < ε := by
  filter_upwards [robust_averages dom hν ha hab hc hε] with n hn
  obtain ⟨hn,η,hη,h⟩ := hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd := div_pos (sub_pos.mpr hab) hn'
  have ht : a + (n:ℝ)*((b-a)/n) ≤ b := by rw [mul_div_cancel₀ _ hn'.ne',add_sub_cancel]
  obtain ⟨Z,hZ,h'⟩ := schedule_exists dom hν ha hd hA hc hη (le_refl n) ht
  refine ⟨hn,Z,hZ,?_⟩
  intro p hp
  obtain ⟨E,hE,hq⟩ := h' p hp
  exact (h p hp E hE).2 _ hq

end SingleControl.Reset
