module
public import SingleControl.InteriorBridgeAnnuli

/-! # Annular stream functions and the saturated local correction formula -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open scoped Topology ContDiff
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

/-- For a field and a correction on disjoint supports, the correction
does not contribute to the mixed term with that field. -/
theorem mixed_right {u v w : Field} (hd : Disjoint (tsupport u) (tsupport w)) :
    mixed u (v-w) = mixed u v := by
  funext x
  by_cases hx : x ∈ tsupport u
  · have hw := notMem_tsupport_iff_eventuallyEq.mp (Set.disjoint_left.mp hd hx)
    exact mixed_congr EventuallyEq.rfl (by simpa using (EventuallyEq.rfl (f := v)).sub hw)
  have hu := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [mixed_congr hu EventuallyEq.rfl,mixed_congr (v := v) hu EventuallyEq.rfl]
  have hz : FlowAnalysis.GlobalVectorCalculus.planarCurl 0 = 0 := by
    simpa only [zero_smul] using TwoDisk.curl_smul (0:ℝ) u
  simp [mixed,hz]

theorem mixed_left {u v w : Field} (hd : Disjoint (tsupport v) (tsupport w)) :
    mixed (u-w) v = mixed u v := by
  have h (a b : Field) : mixed a b = mixed b a := funext fun _ => add_comm _ _
  rw [h,mixed_right hd,h]

theorem sum_shells (ha : ∀ i j, i < j → A.R j < A.r i)
    (c : ℕ → ℝ) (hs : ∀ i ∈ s, Supported O (A.field y i)) :
    let f := ∑ i ∈ s, c i • A.field y i
    Supported O f ∧ Steady f ∧ ∀ x ∈ tsupport f, ∃ i ∈ s, x ∈ tsupport (A.field y i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : (0 : Field) = (0 : ℝ) • A.field y 0 := (zero_smul ℝ _).symm
    have ht := (A.supported y 0).smul 0
    have hu := (A.relocated y 0).smul 0
    rw [← hz] at ht hu
    rw [Finset.sum_empty]
    exact ⟨{ht with inside := by simp},hu,by simp⟩
  | @insert i s hi ih =>
    have hh := hs i (Finset.mem_insert_self _ _)
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    have hb : tsupport (c i • A.field y i) ⊆ tsupport (A.field y i) :=
      tsupport_smul_subset_right (fun _ => c i) _
    refine ⟨(hh.smul _).add h₁,((A.relocated y i).smul _).add h₂ ?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩ := h₃ x hx'
      have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      rcases lt_or_gt_of_ne hne with h|h
      · exact Set.disjoint_left.mp (A.same (ha i j h).le y) (hb hx) hxj
      exact Set.disjoint_left.mp (A.same (ha j i h).le y) hxj (hb hx)
    intro x hx
    rcases tsupport_add _ _ hx with h|h
    · exact ⟨i,Finset.mem_insert_self _ _,hb h⟩
    obtain ⟨j,hj,hxj⟩ := h₃ x h
    exact ⟨j,Finset.mem_insert_of_mem hj,hxj⟩

theorem correction (ha : ∀ i j, i < j → A.R j < A.r i)
    (hs : ∀ i ∈ s, Supported O (A.field y i))
    (h : E.mkQ (A.field y n) ∈ Submodule.span ℝ ((E.mkQ ∘ A.field y) '' (s : Set ℕ))) :
    ∃ f, A.field y n - f ∈ E ∧ Supported O f ∧ Steady f ∧
      ∀ x ∈ tsupport f, ∃ i ∈ s, x ∈ tsupport (A.field y i) := by
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨_,?_,sum_shells ha c hs⟩
  rw [← Submodule.ker_mkQ E,LinearMap.mem_ker,map_sub,map_sum,sub_eq_zero]
  simp only [map_smul]
  exact hc.symm

/-- For sufficiently small centres, the two lists of corrections do
not meet one another or the inner tests. -/
structure Buffer (A : Annuli) (s : Finset ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  center : ∀ i ∈ s, 7*ρ < A.r i
  gap : ∀ i ∈ s, ∀ j ∈ s, i < j → 6*ρ + A.R j < A.r i

theorem buffer (ha : ∀ i j, i < j → A.R j < A.r i) (s : Finset ℕ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Buffer A s ρ := by
  have hc : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i ∈ s, 7*ρ < A.r i := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro i _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (div_pos (A.pos i) (by norm_num : (0:ℝ) < 7)))] with ρ h
    linarith [show ρ < A.r i/7 from h]
  have hg : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i ∈ s, ∀ j ∈ s, i < j → 6*ρ + A.R j < A.r i := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro i _
    apply (eventually_all_finite s.finite_toSet).mpr
    intro j _
    by_cases h : i < j
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (div_pos (sub_pos.mpr (ha i j h)) (by norm_num : (0:ℝ) < 6)))] with ρ hρ
      exact fun _ => by linarith [show ρ < (A.r i - A.R j)/6 from hρ]
    exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [self_mem_nhdsWithin,hc,hg] with ρ h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

end SingleControl.InteriorBridge.Scales
