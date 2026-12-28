module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnCharacteristicData

@[expose] public section

/-!
# The actual raw controlled vector transport along the return schedule

The raw state and forcing are the literal inverse-flow characteristic
formulas.  All flow and fundamental ODE premises of the general characteristic
theorems are discharged by ReturnCharacteristicData.  The endpoints, periodicity,
spacetime smoothness, localization, and actual transport equation follow.
-/

noncomputable section

namespace FlowAnalysis.ReturnCharacteristicFields

open Set Filter Periodization LocalTorusForcing TorusFourier
open ReturnCharacteristicData EulerianCharacteristic
open scoped Topology

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def rawPath (d : Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  CharacteristicControl.eulerianRawPath (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ t x

def rawControl (d : Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  CharacteristicControl.eulerianRawControl (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ t x

theorem rawPath_contDiff (d : Data ω) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => rawPath d v₀ v₁ p.1 p.2) :=
  eulerianRawPath_contDiff (flow d) (fundamental d) (cutoff d) 1 v₀ v₁
    (flow_contDiff d) (inverse_contDiff d) (fundamental_contDiff d) (cutoff_contDiff d)
    h₀ h₁ (denominator_ne_zero d)

theorem rawControl_contDiff (d : Data ω) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => rawControl d v₀ v₁ p.1 p.2) :=
  eulerianRawControl_contDiff (flow d) (fundamental d) (cutoff d) 1 v₀ v₁
    (flow_contDiff d) (inverse_contDiff d) (fundamental_contDiff d) (cutoff_contDiff d)
    h₀ h₁ (denominator_ne_zero d)

theorem rawPath_periodic (d : Data ω) (v₀ v₁ : Plane → Plane)
    (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
    (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x) (t : ℝ) (x : Plane) (k : Lattice) :
    rawPath d v₀ v₁ t (x + shift 1 k) = rawPath d v₀ v₁ t x :=
  CharacteristicGeometry.eulerianRawPath_add (flow d) (fundamental d) (cutoff d) 1 v₀ v₁
    (shift 1 k) (fun s y => flow_shift d s y k) (fun y s => fundamental_periodic d y s k)
    (fun s y => cutoff_periodic d s y k) (fun y => hp₀ y k) (fun y => hp₁ y k) t x

theorem rawControl_periodic (d : Data ω) (v₀ v₁ : Plane → Plane)
    (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
    (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x) (t : ℝ) (x : Plane) (k : Lattice) :
    rawControl d v₀ v₁ t (x + shift 1 k) = rawControl d v₀ v₁ t x :=
  CharacteristicGeometry.eulerianRawControl_add (flow d) (fundamental d) (cutoff d) 1 v₀ v₁
    (shift 1 k) (fun s y => flow_shift d s y k) (fun y s => fundamental_periodic d y s k)
    (fun s y => cutoff_periodic d s y k) (fun y => hp₀ y k) (fun y => hp₁ y k) t x

theorem rawPath_initial (d : Data ω) (v₀ v₁ : Plane → Plane) (x : Plane) :
    rawPath d v₀ v₁ 0 x = v₀ x :=
  CharacteristicControl.eulerianRawPath_initial (flow d) (fundamental d) (cutoff d)
    1 v₀ v₁ (flow_initial d) (fundamental_initial d) x

theorem rawPath_final (d : Data ω) (v₀ v₁ : Plane → Plane) (x : Plane) :
    rawPath d v₀ v₁ 1 x = v₁ x :=
  CharacteristicControl.eulerianRawPath_final (flow d) (fundamental d) (cutoff d)
    1 v₀ v₁ (denominator_ne_zero d) x

/-- Every derivative is an actual derivative of the explicit raw field.
The coefficient is the actual spatial Jacobian of the constructed U. -/
theorem rawPath_equation (d : Data ω) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) (t : ℝ) (x : Plane) :
    deriv (fun s => rawPath d v₀ v₁ s x) t +
      fderiv ℝ (rawPath d v₀ v₁ t) x (U d t x) +
      fderiv ℝ (U d t) x (rawPath d v₀ v₁ t x) = rawControl d v₀ v₁ t x := by
  unfold rawPath rawControl
  simpa only [matrix_eq_fderiv] using
    eulerianRawPath_actual_equation (flow d) (fundamental d) (cutoff d) 1 v₀ v₁
      (matrix d) (U d) (flow_contDiff d) (inverse_contDiff d) (fundamental_contDiff d)
      (cutoff_contDiff d) h₀ h₁ (denominator_ne_zero d) t x
      (flow_hasDerivAt d t) (fundamental_hasDerivAt d t)

theorem rawPath_joint_equation (d : Data ω) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) (t : ℝ) (x : Plane) :
    fderiv ℝ (fun p : ℝ × Plane => rawPath d v₀ v₁ p.1 p.2) (t, x) (1, 0) +
      fderiv ℝ (fun p : ℝ × Plane => rawPath d v₀ v₁ p.1 p.2) (t, x) (0, U d t x) +
      fderiv ℝ (fun p : ℝ × Plane => U d p.1 p.2) (t, x) (0, rawPath d v₀ v₁ t x) =
      rawControl d v₀ v₁ t x := by
  unfold rawPath rawControl
  simpa only [ReturnCharacteristicData.matrix, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using
    eulerianRawPath_actual_fderiv_equation (flow d) (fundamental d) (cutoff d) 1 v₀ v₁
      (matrix d) (U d) (flow_contDiff d) (inverse_contDiff d) (fundamental_contDiff d)
      (cutoff_contDiff d) h₀ h₁ (denominator_ne_zero d) t x
      (flow_hasDerivAt d t) (fundamental_hasDerivAt d t)

theorem rawControl_eq_zero_of_cutoff_zero (d : Data ω) (v₀ v₁ : Plane → Plane)
    {t : ℝ} {x : Plane} (hκ : cutoff d t x = 0) : rawControl d v₀ v₁ t x = 0 :=
  CharacteristicControl.eulerianRawControl_eq_zero_of_cutoff_zero
    (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ hκ

theorem rawControl_spatial_tsupport (d : Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) :
    tsupport (rawControl d v₀ v₁ t) ⊆ toTorus ⁻¹' tsupport d.χ :=
  (CharacteristicControl.eulerianRawControl_tsupport_subset
    (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ t).trans (cutoff_spatial_tsupport d t)

theorem rawControl_localized (d : Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) :
    tsupport (rawControl d v₀ v₁ t) ⊆ toTorus ⁻¹' ω :=
  (rawControl_spatial_tsupport d v₀ v₁ t).trans (preimage_mono d.χ_support)

theorem rawControl_time_tsupport (d : Data ω) (v₀ v₁ : Plane → Plane) :
    tsupport (rawControl d v₀ v₁) ⊆ tsupport (cutoff d) := by
  apply closure_mono
  intro t ht hz
  apply ht
  funext x
  apply rawControl_eq_zero_of_cutoff_zero
  exact congrFun hz x

theorem rawControl_time_tsupport_subset (d : Data ω) (v₀ v₁ : Plane → Plane) :
    tsupport (rawControl d v₀ v₁) ⊆ Ioo (0 : ℝ) 1 :=
  (rawControl_time_tsupport d v₀ v₁).trans (cutoff_time_tsupport_subset d)

theorem rawControl_joint_tsupport (d : Data ω) (v₀ v₁ : Plane → Plane) :
    tsupport (fun p : ℝ × Plane => rawControl d v₀ v₁ p.1 p.2) ⊆
      tsupport (SmoothFlowWords.visitingWindow d.word) ×ˢ (toTorus ⁻¹' tsupport d.χ) :=
  (eulerianRawControl_joint_tsupport_subset (flow d) (fundamental d) (cutoff d)
    1 v₀ v₁).trans (cutoff_joint_tsupport d)

theorem rawControl_joint_localized (d : Data ω) (v₀ v₁ : Plane → Plane) :
    tsupport (fun p : ℝ × Plane => rawControl d v₀ v₁ p.1 p.2) ⊆
      Ioo (0 : ℝ) 1 ×ˢ (toTorus ⁻¹' ω) :=
  (rawControl_joint_tsupport d v₀ v₁).trans
    (prod_mono (SmoothFlowWords.visitingWindow_tsupport_subset d.word)
      (preimage_mono d.χ_support))

theorem matrix_eq_zero_of_velocity_zero (d : Data ω) {t : ℝ} (hz : U d t = 0) (x : Plane) :
    matrix d t x = 0 := by
  rw [matrix_eq_fderiv, hz]
  simp

/-- A common actual zero interval for the velocity and cutoff exists near
each temporal endpoint, from their proved closed support containment. -/
theorem exists_zero_interval (d : Data ω) (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ l r : ℝ, a ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, U d t = 0 ∧ cutoff d t = 0 := by
  have hnot : a ∉ tsupport (U d) ∪ tsupport (cutoff d) := by
    intro h
    have hi : a ∈ Ioo (0 : ℝ) 1 := h.elim
      (fun h => U_tsupport_subset d h) (fun h => cutoff_time_tsupport_subset d h)
    rcases ha with rfl | rfl <;> simp at hi
  have hn : (tsupport (U d) ∪ tsupport (cutoff d))ᶜ ∈ 𝓝 a :=
    ((isClosed_tsupport (U d)).union (isClosed_tsupport (cutoff d))).isOpen_compl.mem_nhds hnot
  obtain ⟨l, r, ha, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  refine ⟨l, r, ha, fun t ht => ?_⟩
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hs ht (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => hs ht (Or.inr h))⟩

theorem exists_common_initial_plateau (d : Data ω) :
    ∃ l r : ℝ, (0 : ℝ) ∈ Ioo l r ∧
      ∀ t ∈ Ioo l r, ∀ v₀ v₁ : Plane → Plane, rawPath d v₀ v₁ t = v₀ := by
  obtain ⟨l, r, h0, hz⟩ := exists_zero_interval d 0 (Or.inl rfl)
  refine ⟨l, r, h0, fun t ht v₀ v₁ => funext fun x => ?_⟩
  exact CharacteristicGeometry.eulerianRawPath_initial_plateau
    (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ (matrix d) (U d)
    (convex_Ioo l r) (fun s _ => flow_hasDerivAt d s)
    (fun s _ => fundamental_hasDerivAt d s)
    (fun s hs x => congrFun (hz s hs).1 x)
    (fun s hs => matrix_eq_zero_of_velocity_zero d (hz s hs).1)
    (flow_initial d) (fundamental_initial d) h0 ht
    (fun s hs x => congrFun (hz s ((convex_Ioo l r).ordConnected.uIcc_subset h0 ht hs)).2 x) x

theorem exists_common_final_plateau (d : Data ω) :
    ∃ l r : ℝ, (1 : ℝ) ∈ Ioo l r ∧
      ∀ t ∈ Ioo l r, ∀ v₀ v₁ : Plane → Plane, rawPath d v₀ v₁ t = v₁ := by
  obtain ⟨l, r, h1, hz⟩ := exists_zero_interval d 1 (Or.inr rfl)
  refine ⟨l, r, h1, fun t ht v₀ v₁ => funext fun x => ?_⟩
  exact CharacteristicGeometry.eulerianRawPath_final_plateau
    (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ (matrix d) (U d)
    (convex_Ioo l r) (fun s _ => flow_hasDerivAt d s)
    (fun s _ => fundamental_hasDerivAt d s)
    (fun s hs x => congrFun (hz s hs).1 x)
    (fun s hs => matrix_eq_zero_of_velocity_zero d (hz s hs).1)
    (fun ξ => ((trajectoryCutoff_contDiff (flow d) (cutoff d)
      (flow_contDiff d) (cutoff_contDiff d)).continuous.comp
        (continuous_id.prodMk continuous_const)))
    (denominator_ne_zero d) h1 ht
    (fun s hs x => congrFun (hz s ((convex_Ioo l r).ordConnected.uIcc_subset ht h1 hs)).2 x) x

theorem rawPath_initial_plateau (d : Data ω) (v₀ v₁ : Plane → Plane) :
    ∃ l r : ℝ, (0 : ℝ) ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, rawPath d v₀ v₁ t = v₀ := by
  obtain ⟨l, r, h0, h⟩ := exists_common_initial_plateau d
  exact ⟨l, r, h0, fun t ht => h t ht v₀ v₁⟩

theorem rawPath_final_plateau (d : Data ω) (v₀ v₁ : Plane → Plane) :
    ∃ l r : ℝ, (1 : ℝ) ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, rawPath d v₀ v₁ t = v₁ := by
  obtain ⟨l, r, h1, h⟩ := exists_common_final_plateau d
  exact ⟨l, r, h1, fun t ht => h t ht v₀ v₁⟩

end FlowAnalysis.ReturnCharacteristicFields
