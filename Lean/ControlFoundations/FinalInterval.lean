module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakGluing
public import ControlFoundations.DirectControl
public import ControlFoundations.ForcedMean

/-!
# A prescribed force before the final control interval

The first solution is arbitrary. Across both intervals the prescribed
force may also contain an arbitrary pressure component and an admissible
combination of the two profiles. The latter is subtracted from the
control. Testing against constants gives the exact mean at the switch,
even when the first force changes that mean.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FinalInterval

open Set MeasureTheory Registry WeakGluing ForceProjection Momentum

abbrev Coeff := Fin 2 → ℝ → ℝ

def shift (S : ℝ) (c : Coeff) : Coeff := fun i t => c i (t-S)

variable {S D T ν : ℝ} {c d : Coeff} {g : Fin 2 → C(Torus,Plane)}
  {ω : Set Torus} {f q u v : ℝ → L2} {u₀ : L2}

theorem shift_admissible (hS : 0 ≤ S) (hc : Admissible D c) :
    Admissible (S+D) (shift S c) := by
  intro i
  have hs : tsupport (shift S c i) ⊆ Ioo 0 (S+D) := by
    have he : tsupport (shift S c i) ⊆ (fun t => t-S) ⁻¹' tsupport (c i) := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
      intro t ht
      exact subset_tsupport (c i) ht
    intro t ht
    have h : t-S ∈ Ioo 0 D := (hc i).2.2 (he ht)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨(hc i).1.comp (contDiff_id.sub contDiff_const),?_,hs⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)

theorem sub_admissible (hc : Admissible T c) (hd : Admissible T d) :
    Admissible T (c-d) := by
  intro i
  exact ⟨(hc i).1.sub (hd i).1,(hc i).2.1.sub (hd i).2.1,
    (tsupport_sub (c i) (d i)).trans (union_subset (hc i).2.2 (hd i).2.2)⟩

theorem zero_admissible (T : ℝ) : Admissible T 0 := by
  intro i
  exact ⟨contDiff_const,HasCompactSupport.zero,by simp⟩

theorem forcing_sub (g : Fin 2 → C(Torus,Plane)) (c d : Coeff) (t : ℝ) :
    forcing g (c-d) t = forcing g c t - forcing g d t := by
  simp only [forcing,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem join_force (S : ℝ) (q : ℝ → L2) (g : Fin 2 → C(Torus,Plane))
    (hc : Admissible D c) (t : ℝ) :
    join S q (totalForce 0 g c) t = join S q 0 t + forcing g (shift S c) t := by
  rcases le_or_gt t S with ht | ht
  · have hz : ∀ i, shift S c i t = 0 := by
      intro i
      by_contra hn
      exact (not_lt_of_ge (sub_nonpos.mpr ht)) ((hc i).2.2 (subset_tsupport (c i) hn)).1
    simp only [join_left _ _ ht,forcing,hz,zero_smul,Finset.sum_const_zero,add_zero]
  · rw [join_right _ _ ht,join_right _ _ ht]
    rfl

/-- The prescribed force agrees, after projection, with the first
force extended by zero, plus a smooth combination of the profiles. -/
def Decomposition (S T : ℝ) (g : Fin 2 → C(Torus,Plane)) (f q : ℝ → L2) (d : Coeff) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T),
    project (f t) = project (totalForce (join S q 0) g d t)

theorem graft (hS : 0 < S) (hD : 0 < D) (hu : Solution ν S u₀ q u)
    (hv : Solution ν D (u S) (totalForce 0 g c) v)
    (hc : Admissible D c) (he : Decomposition S (S+D) g f q d) :
    Solution ν (S+D) u₀ (totalForce f g (shift S c - d)) (join S u v) := by
  refine solution_congr ?_ (join_solution hS hD hu hv)
  filter_upwards [he] with t ht
  rw [join_force S q g hc, totalForce, map_add _ (f t), ht, totalForce,
    forcing_sub, map_add, map_add, map_sub]
  abel

theorem switch_mean {r : ℕ} (hS : 0 < S) (hD : 0 < D) (hg : Registry.Profiles ω g)
    (hf : PrescribedForce r (S+D) f) (hu : Solution ν S u₀ q u)
    (he : Decomposition S (S+D) g f q d) :
    mean (u S) = mean u₀ + (∫ t in (0 : ℝ)..S+D, mean (f t)) := by
  have hv : IsReal u₀ := hu.initial ▸ (hu.solenoidal 0 ⟨le_rfl,hS.le⟩).1
  funext i
  let e := toL2 (constantField (direction i))
  have hi : (fun t => (mean (f t) i).re) =ᵐ[volume.restrict (Icc 0 (S+D))]
      join S (fun t => pairing (q t) e) 0 := by
    filter_upwards [he] with t ht
    have ha : mean (f t) = mean (totalForce (join S q 0) g d t) := by
      rw [← project_mean,ht,project_mean]
    rw [ha,← pairing_coordinate,total_force_observation hg]
    rcases le_or_gt t S with hl | hl
    · rw [join_left _ _ hl,join_left _ _ hl]
      exact (pairing_coordinate _ _).symm
    · rw [join_right _ _ hl,join_right _ _ hl,← pairing_coordinate]
      simp [pairing]
  have hSD : S+D ∈ Icc 0 (S+D) := ⟨(add_pos hS hD).le,le_rfl⟩
  have h := solution_constant_test_balance hu (direction i) S ⟨hS.le,le_rfl⟩
  rw [pairing_coordinate,pairing_coordinate] at h
  have hj := join_integral_right (f := fun t => pairing (q t) e) (g := 0) hS hD
    (constant_test_balance hu.momentum (direction i)).1 integrableOn_zero
    (show S+D ∈ Icc S (S+D) from ⟨le_add_of_nonneg_right hD.le,le_rfl⟩)
  simp only [Pi.zero_apply,intervalIntegral.integral_zero,add_zero] at hj
  rw [Pi.add_apply,ForcedMean.integral_mean_apply hf i hSD,ForceProjection.integral_congr hi hSD,
    hj,← ForcedMean.real_mean (hu.solenoidal S ⟨hS.le,le_rfl⟩).1 i,h,Complex.ofReal_add,
    ForcedMean.real_mean hv i]

/-- Unforced controllability for a fixed pair and a fixed observation space. -/
def Controls (g : Fin 2 → C(Torus,Plane)) (E : Submodule ℝ L2) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ x y : L2, Velocity x → Velocity y → MemHs r y → mean y = mean x →
    ∀ ε : ℝ, 0 < ε → ∃ c : Coeff, Admissible T c ∧ ∃ u : ℝ → L2,
      Solution ν T x (totalForce 0 g c) u ∧ Terminal r ε E (u T) y

/-- No restriction on the first trajectory beyond the weak solution
requirements. In particular it need not be smooth at the joining time. -/
theorem control_after {r : ℕ} {target : L2} {E : Submodule ℝ L2}
    (hg : Registry.Profiles ω g) (hcontrol : Controls g E)
    (hν : 0 < ν) (hS : 0 < S) (hST : S < T)
    (hf : PrescribedForce r T f) (hu : Solution ν S u₀ q u)
    (hd : Admissible T d) (he : Decomposition S T g f q d)
    (ht : Velocity target) (hr : MemHs r target)
    (hm : mean target = mean u₀ + (∫ t in (0 : ℝ)..T, mean (f t)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Coeff, Admissible T c ∧ ∃ w : ℝ → L2, Solution ν T u₀ (totalForce f g c) w ∧
      Terminal r ε E (w T) target := by
  obtain ⟨D,hD,rfl⟩ : ∃ D, 0 < D ∧ T = S+D := ⟨T-S,sub_pos.mpr hST,by ring⟩
  have hmean := hm.trans (switch_mean hS hD hg hf hu he).symm
  obtain ⟨c,hc,v,hv,hend⟩ := hcontrol ν D hν hD r (u S) target
    (hu.solenoidal _ ⟨hS.le,le_rfl⟩) ht hr hmean ε hε
  refine ⟨_,sub_admissible (shift_admissible hS.le hc) hd,_,graft hS hD hu hv hc he,?_⟩
  rwa [join_terminal _ _ hD]

end ControlFoundations.FinalInterval
