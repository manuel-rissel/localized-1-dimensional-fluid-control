module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.DiskControl.Quotient

/-! # Uniform translations in energy space -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ} {v : X Ω}
  {L : Solenoidal Ω →L[ℝ] ℝ}
  {K : Type} [MetricSpace K] [CompactSpace K] {D : Set C(K,X Ω)}

abbrev project (K : Type) [MetricSpace K] [CompactSpace K] (Ω : Set Plane) :=
  ContinuousLinearMap.compLeftContinuous ℝ K (energy Ω)

/-- Energy closure of the strong endpoints, uniformly on K. -/
def reached (D : Set C(K,X Ω)) := closure (project K Ω '' D)

theorem closed (D : Set C(K,X Ω)) : IsClosed (reached D) := isClosed_closure

theorem actual {U : C(K,X Ω)} (hu : U ∈ D) : project K Ω U ∈ reached D :=
  subset_closure ⟨U,hu,rfl⟩

theorem lift {U : C(K,X Ω)} (hu : U ∈ closure D) : project K Ω U ∈ reached D :=
  closure_minimal (s := D) (t := project K Ω ⁻¹' reached D)
    (fun _ h => actual h) ((closed _).preimage (project K Ω).continuous) hu

variable {W : C(K,Solenoidal Ω)}

theorem on_reached {F : C(K,Solenoidal Ω) → C(K,Solenoidal Ω)}
    (hc : Continuous F) (h : ∀ U ∈ D, F (project K Ω U) ∈ reached D)
    (hw : W ∈ reached D) : F W ∈ reached D := by
  refine closure_minimal (s := project K Ω '' D) (t := F ⁻¹' reached D)
    ?_ ((closed D).preimage hc) hw
  rintro _ ⟨U,hu,rfl⟩
  exact h _ hu

theorem translate_one (hi : E ≤ directions D) (hw : W ∈ reached D)
    {z : Solenoidal Ω} (hz : z ∈ space E) (a : C(K,ℝ)) :
    W + a • ContinuousMap.const K z ∈ reached D := by
  let F := fun x : Solenoidal Ω => W + a • ContinuousMap.const K x
  have hf : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (W.continuous.comp continuous_snd).add
      ((a.continuous.comp continuous_snd).smul continuous_fst)
  refine closure_minimal (s := (E.map (energy Ω).toLinearMap : Set (Solenoidal Ω)))
    (t := F ⁻¹' reached D) ?_ ((closed D).preimage hf) hz
  rintro _ ⟨x,hx,rfl⟩
  refine on_reached (F := fun V => V + a • ContinuousMap.const K (energy Ω x))
    (continuous_id.add continuous_const) ?_ hw
  intro U hu
  have he : project K Ω U + a • ContinuousMap.const K (energy Ω x) =
      project K Ω (U + a • ContinuousMap.const K x) := by
    ext1 k
    change energy Ω (U k) + a k • energy Ω x = energy Ω (U k + a k • x)
    rw [map_add,map_smul]
  rw [he]
  exact lift (hi hx _ (subset_closure hu) a)

/-- Project finite approximations of a continuous family into the
energy closure. This preserves uniformity even if the projection is
oblique. -/
theorem translate (hi : E ≤ directions D) (hw : W ∈ reached D)
    (P : Solenoidal Ω →L[ℝ] Solenoidal Ω) (hp : ∀ x, P x ∈ space E)
    (Y : C(K,Solenoidal Ω)) :
    W + P.compLeftContinuous ℝ K Y ∈ reached D := by
  classical
  let J := P.compLeftContinuous ℝ K
  let G := fun U : C(K,Solenoidal Ω) => W + J U
  have hg : Continuous G := continuous_const.add J.continuous
  let A := G ⁻¹' reached D
  have hc : IsClosed A := (closed D).preimage hg
  change Y ∈ A
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,a,ha⟩ := ControlFoundations.Families.finite_combination_approximation
    (univ : Set (Solenoidal Ω)) dense_univ Y ε hε
  let u : s → C(K,Solenoidal Ω) := fun d => a d • ContinuousMap.const K d.val.val
  have add : ∀ t : Finset s, W + J (∑ d ∈ t, u d) ∈ reached D := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hw
    | @insert d t hd ih =>
      have he : J (u d) = a d • ContinuousMap.const K (P d.val.val) := by
        ext1 k
        exact P.map_smul (a d k) _
      rw [Finset.sum_insert hd,map_add,he,add_comm (a d • _),← add_assoc]
      exact translate_one hi ih (hp _) _
  exact ⟨∑ d, u d,add Finset.univ,by rw [dist_comm]; exact ha⟩

theorem full (hi : E ≤ directions D) (hn : D.Nonempty) (ht : space E = ⊤)
    (Y : C(K,Solenoidal Ω)) : Y ∈ reached D := by
  obtain ⟨U,hu⟩ := hn
  have h := translate hi (actual hu) (ContinuousLinearMap.id ℝ _)
    (by simp [ht]) (Y - project K Ω U)
  change project K Ω U + (Y - project K Ω U) ∈ reached D at h
  rwa [add_sub_cancel] at h

theorem Coordinate.same (hl : Coordinate E L v) (hi : E ≤ directions D)
    (hw : W ∈ reached D) {Y : C(K,Solenoidal Ω)} (he : ∀ k, L (Y k) = L (W k)) :
    Y ∈ reached D := by
  let P := ContinuousLinearMap.id ℝ (Solenoidal Ω) - L.smulRight (energy Ω v)
  have hp (x) : P x ∈ space E := by
    rw [← hl.kernel]
    change L (x - L x • energy Ω v) = 0
    rw [map_sub,map_smul,hl.unit,smul_eq_mul,mul_one,sub_self]
  have ha : W + P.compLeftContinuous ℝ K (Y-W) = Y := by
    ext1 k
    change W k + ((Y k-W k) - L (Y k-W k) • energy Ω v) = Y k
    rw [map_sub,he,sub_self,zero_smul,sub_zero,add_sub_cancel]
  rw [← ha]
  exact translate hi hw P hp _

theorem extend_small {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ U ∈ D, ∀ a : C(K,ℝ), ‖a‖ < δ →
      project K Ω U + a • ContinuousMap.const K (energy Ω v) ∈ reached D)
    (hw : W ∈ reached D) (A : C(K,ℝ)) :
    W + A • ContinuousMap.const K (energy Ω v) ∈ reached D := by
  obtain ⟨n,hn⟩ := exists_nat_gt (‖A‖/δ)
  have hn' := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ ‖A‖/δ) hn
  let a := (n:ℝ)⁻¹ • A
  let z := a • ContinuousMap.const K (energy Ω v)
  have ha : ‖a‖ < δ := by
    rw [show a = (n:ℝ)⁻¹ • A from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_lt_iff₀ hn']
    exact (div_lt_iff₀ hδ).mp hn
  have hs (i : ℕ) : W + i • z ∈ reached D := by
    induction i with
    | zero => simpa using hw
    | succ i ih =>
      rw [succ_nsmul,← add_assoc]
      exact on_reached (F := fun Y => Y + z) (continuous_id.add continuous_const)
        (fun U hU => h _ hU a ha) ih
  have he : n • z = A • ContinuousMap.const K (energy Ω v) := by
    ext1 k
    change n • (((n:ℝ)⁻¹ * A k) • energy Ω v) = A k • energy Ω v
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
  rw [← he]
  exact hs n

theorem Coordinate.full_of_small (hl : Coordinate E L v) (hi : E ≤ directions D)
    (hn : D.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ U ∈ D, ∀ a : C(K,ℝ), ‖a‖ < δ →
      project K Ω U + a • ContinuousMap.const K (energy Ω v) ∈ reached D)
    (Y : C(K,Solenoidal Ω)) : Y ∈ reached D := by
  obtain ⟨U,hu⟩ := hn
  let a := L.compLeftContinuous ℝ K (Y - project K Ω U)
  apply hl.same hi (extend_small hδ h (actual hu) a)
  intro k
  change L (Y k) = L (energy Ω (U k) + L (Y k-energy Ω (U k)) • energy Ω v)
  rw [map_add,map_smul,hl.unit,smul_eq_mul,mul_one,map_sub,add_sub_cancel]

end Planar.Interior.DiskControl
