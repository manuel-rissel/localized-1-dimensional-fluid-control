module
public import SingleControl.JointExtensionData

/-! # An arclength L² formulation of finite simultaneous availability -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}


def ListSignal (w : BoundaryData c) (A : L → ℝ → ℝ) (S : Finset (Fin n))
    (P : Fin n → BoundaryData c) (D : Fin n → L → ℝ → ℝ) (G : C(L,Signals c T)) : Prop :=
  ∀ y, ∀ᵐ t ∂time T, G y t = A y t • w + ∑ j ∈ S, D j y t • P j

/-- One smooth background and all the effective coefficients have a common
compact support, which can always be obtained by taking the finite union. -/
def Attains (dom : Domain Ω Γ) (Y : H Ω) (φ : ℝ → ℝ) (w : BoundaryData c)
    (P : Fin n → BoundaryData c) (S : Finset (Fin n)) : Prop :=
  ∀ {T η ε : ℝ}, 0 < T → 0 < η → 0 < ε →
  ∀ {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
  ∀ (X₀ : C(K,Solenoidal Ω)) (f : C(K,Drive Ω T))
    {A : L → ℝ → ℝ} {D : Fin n → L → ℝ → ℝ} {I : Set ℝ},
    Cone.Background T T I A → (∀ j, Cone.Background T T I (D j)) →
    ∀ G : C(L,Signals c T), ListSignal w A S P D G →
    ∃ B, Realizes dom Y φ X₀ f A G B η ε

theorem common (ha : ∃ I, Cone.Background T T I A)
    (hd : ∀ j, ∃ J, Cone.Background T T J (D j)) :
    ∃ I, Cone.Background T T I A ∧ ∀ j, Cone.Background T T I (D j) := by
  obtain ⟨I,hI⟩ := ha
  choose J hJ using hd
  let E := I ∪ ⋃ j, J j
  have he : IsCompact E := hI.compact.union (isCompact_iUnion fun j => (hJ j).compact)
  have hi : E ⊆ Ioo (T-T) T := union_subset hI.inner (iUnion_subset fun j => (hJ j).inner)
  refine ⟨E,⟨hI.valid,he,hi,fun y => (hI.common y).trans subset_union_left,hI.joint⟩,?_⟩
  exact fun j => ⟨(hJ j).valid,he,hi,fun y => ((hJ j).common y).trans
    ((subset_iUnion J j).trans subset_union_right),(hJ j).joint⟩

theorem signals (w : BoundaryData c) (S : Finset (Fin n)) (P : Fin n → BoundaryData c)
    (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j)) :
    ∃ G : C(L,Signals c T), ListSignal w A S P D G := by
  have hu : Continuous (fun z : L × ℝ => A z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using ha.joint 0
  have hv (j) : Continuous (fun z : L × ℝ => D j z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using (hd j).joint 0
  have hc : Continuous (fun z : L × ℝ =>
      A z.1 z.2 • w + ∑ j ∈ S, D j z.1 z.2 • P j) :=
    (hu.smul continuous_const).add
      (continuous_finsetSum _ fun j _ => (hv j).smul continuous_const)
  obtain ⟨G,hG,hg⟩ := joint_on_compact (time T) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) hc
  exact ⟨⟨G,hG⟩,hg⟩

theorem ListSignal.off (hg : ListSignal w A S P D G)
    (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j)) (y : L) :
    ∀ᵐ t ∂time T, t ∉ I → G y t = 0 := by
  filter_upwards [hg y] with t ht hi
  have ho (j) : D j y t = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hi ((hd j).common y h))
  have hz : A y t = 0 := image_eq_zero_of_notMem_tsupport (fun h => hi (ha.common y h))
  simp only [ht,hz,ho,zero_smul,Finset.sum_const_zero,zero_add]

theorem ListSignal.idle (hg : ListSignal w A S P D G)
    (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j))
    (hb : 0 ≤ b) (he : I ⊆ Ioo a b) (y : L) : Idle b (A y) (G y) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb) (hg.off ha hd y)]
      with t ht hv
  have hi : t ∉ I := fun h => ht.1.not_gt (he h).2
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hi (ha.common y h)),hv hi⟩


end SingleControl.Reflection.Joint
