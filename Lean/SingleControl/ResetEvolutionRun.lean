module
public import SingleControl.ResetEvolutionContinuity

/-! # Perturbing the averaging operations in the velocity norm -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {n k : ℕ} {p : Data Ω b}

/-- The error is measured after the spatial update, in velocity energy.
Slot zero just continues the free delay and takes no error. -/
def restart (dom : Domain Ω Γ) (e : Scalar Ω) (k : ℕ) (q : Scalar Ω)
    (d : Solenoidal Ω) : Solenoidal Ω :=
  if k = 0 then Free.tangent (reconstruction dom.curl_bijective q)
  else Free.tangent (reconstruction dom.curl_bijective (average e q)) + d

abbrev Errors (Ω : Set Plane) (n : ℕ) := Fin n → Solenoidal Ω

/-- The input to each update is the vorticity actually reached. Physical
time elapsed before free interval k is a + kδ. -/
def Run (dom : Domain Ω Γ) (ν a δ : ℝ) (e : Scalar Ω)
    (p : Data Ω b) (E : Errors Ω n) : ℕ → Scalar Ω → Prop
  | 0, q => Gap ν a (⇑p.2) p.1 q
  | k+1, q => ∃ h : k < n, ∃ r, Run dom ν a δ e p E k r ∧
      Gap ν δ (fun t => p.2 (a+(k*δ+t))) (restart dom e k r (E ⟨k,h⟩)) q

theorem restart_continuous (dom : Domain Ω Γ) (e : Scalar Ω) (k : ℕ)
    {I : Type} [TopologicalSpace I] {f : I → Scalar Ω} {g : I → Solenoidal Ω}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => restart dom e k (f i) (g i)) := by
  have hc : Continuous (fun x : Scalar Ω => Free.tangent (reconstruction dom.curl_bijective x)) :=
    ((val Ω).continuous.comp (reconstruction dom.curl_bijective).continuous).subtype_mk _
  by_cases hk : k = 0
  · simp only [restart,ite_eq_left hk]
    exact hc.comp hf
  · simp only [restart,ite_eq_right hk]
    have he : Continuous (fun i => average e (f i)) :=
      (((continuous_const.inner (𝕜 := ℝ) hf).div_const _).smul continuous_const)
    exact (hc.comp he).add hg

theorem run_continuous (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hd : 0 < δ)
    (e : Scalar Ω) (hk : k ≤ n) (ht : a + k * δ ≤ b) :
    ∃ Z : C(Data Ω b × Errors Ω n, Scalar Ω), ∀ r,
      Run dom ν a δ e r.1 r.2 k (Z r) ∧
      ∀ q, Run dom ν a δ e r.1 r.2 k q → q = Z r := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht
    obtain ⟨S,hS⟩ := initial_continuous dom hν ha ht
    refine ⟨⟨fun r => S r.1,S.continuous.comp continuous_fst⟩,fun r =>
      ⟨hS r.1,fun q hq => ?_⟩⟩
    exact Gap.unique hq (hS r.1) dom hν ha ((Lp.memLp r.1.2).mono_measure
      (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht)))
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have hs : 0 ≤ (k:ℝ)*δ := by positivity
    obtain ⟨Z,hZ⟩ := ih (Nat.le_of_succ_le hk) (by linarith)
    obtain ⟨S,hS⟩ := shifted_continuous dom hν hd ha.le hs ht
    let U (r : Data Ω b × Errors Ω n) := (restart dom e k (Z r) (r.2 ⟨k,hk⟩),r.1.2)
    have hE : Continuous (fun r : Data Ω b × Errors Ω n => r.2 ⟨k,hk⟩) :=
      (continuous_apply (⟨k,hk⟩ : Fin n)).comp continuous_snd
    have hU : Continuous U :=
      (restart_continuous dom e k Z.continuous hE).prodMk
        continuous_fst.snd
    refine ⟨⟨fun r => S (U r),S.continuous.comp hU⟩,fun r =>
      ⟨⟨hk,_,(hZ r).1,hS (U r)⟩,?_⟩⟩
    rintro q ⟨i,t,ht',hq⟩
    rw [(hZ r).2 _ ht'] at hq
    apply Gap.unique hq (hS (U r)) dom hν hd
    have hf := Planar.Interior.Passage.shift_force (add_nonneg ha.le hs)
      (le_add_of_nonneg_right hd.le) (show a+k*δ+δ ≤ b from by rwa [add_assoc]) (Lp.memLp r.1.2)
    rw [add_sub_cancel_left] at hf
    simpa only [add_assoc] using hf

theorem Gap.step (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ)))
    (h : Gap ν δ F (Free.tangent (reconstruction dom.curl_bijective q)) e) :
    ∃ p : Step ν δ F q, p.path.z δ = e := by
  obtain ⟨u,v,hv,rfl⟩ := h
  obtain ⟨r⟩ := dom.strong_evolution hν δ hd (reconstruction dom.curl_bijective q) F hf u
  exact ⟨⟨_,curl_reconstruction _ _,u,r⟩,
    (r.value δ (right_mem_Icc.mpr hd.le) v hv).symm⟩

theorem run_mesh (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ) (ha : 0 < a)
    (B : Scalar Ω →L[ℝ] H Ω) (ht : a + (↑(k+1 : ℕ):ℝ) * δ ≤ b)
    (h : Run dom ν a δ e p (0 : Errors Ω n) (k+1) q) :
    ∃ u : EnergyVelocity Ω ν a p.1.val (⇑p.2), ∃ v : X Ω, val Ω v = u.U a ∧
      ∃ z G V, Mesh ν δ (fun t => p.2 (a+t)) (curl Ω v) e B ((↑(k+1 : ℕ):ℝ) * δ) z G V ∧
        z ((↑(k+1 : ℕ):ℝ) * δ) = q := by
  induction k generalizing q with
  | zero =>
    obtain ⟨_,r,hr,hq⟩ := h
    obtain ⟨u,v,hv,rfl⟩ := (show Gap ν a (⇑p.2) p.1 r from hr)
    simp only [Nat.zero_add,Nat.cast_one,one_mul] at ht ⊢
    simp only [restart,ite_true,Nat.cast_zero,zero_mul,zero_add] at hq
    have hf := Planar.Interior.Passage.shift_force ha.le (le_add_of_nonneg_right hd.le) ht (Lp.memLp p.2)
    rw [add_sub_cancel_left] at hf
    obtain ⟨r,hr⟩ := Gap.step dom hν hd hf hq
    exact ⟨u,v,hv,_,_,_,.first r,hr⟩
  | succ k ih =>
    obtain ⟨_,r,hr,hq⟩ := h
    rw [Nat.cast_succ (k+1),add_mul,one_mul] at ht ⊢
    obtain ⟨u,v,hv,z,G,V,H,hz⟩ := ih (by linarith) hr
    have hs : 0 ≤ (↑(k+1 : ℕ):ℝ)*δ := by positivity
    have hf := Planar.Interior.Passage.shift_force (add_nonneg ha.le hs)
      (le_add_of_nonneg_right hd.le)
      (show a+(↑(k+1 : ℕ):ℝ)*δ+δ ≤ b from by rwa [add_assoc]) (Lp.memLp p.2)
    rw [add_sub_cancel_left] at hf
    simp only [add_assoc] at hf
    simp only [restart,Nat.succ_ne_zero,ite_false,Pi.zero_apply,add_zero,← hz] at hq
    obtain ⟨s,hs'⟩ := Gap.step dom hν hd hf hq
    exact ⟨u,v,hv,_,_,_,.next H s,by rw [stitch_right _ _ (lt_add_of_pos_right _ hd),
      add_sub_cancel_left,hs']⟩

theorem run_experiment (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (B : Scalar Ω →L[ℝ] H Ω) (hn : 0 < n)
    (h : Run dom ν a ((b-a)/n) e p (0 : Errors Ω n) n q) :
    ∃ z, Experiment ν a b n p.1.val (⇑p.2) e B z ∧ z (b-a) = q := by
  cases n with
  | zero => omega
  | succ k =>
    have hd := div_pos (sub_pos.mpr hab) (show 0 < (↑(k+1 : ℕ):ℝ) by positivity)
    have he : (↑(k+1 : ℕ):ℝ) * ((b-a)/↑(k+1 : ℕ)) = b-a := mul_div_cancel₀ _ (by positivity)
    obtain ⟨u,v,hv,z,G,V,H,hz⟩ := run_mesh dom hν hd ha B (by rw [he,add_sub_cancel]) h
    rw [he] at H hz
    exact ⟨z,⟨u,v,hv,G,V,H⟩,hz⟩

end SingleControl.Reset
