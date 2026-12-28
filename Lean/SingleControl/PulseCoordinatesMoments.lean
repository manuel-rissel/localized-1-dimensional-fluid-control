module
public import SingleControl.PulseCoordinatesCells

/-! # The prescribed first moment on a cell -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral (Cells meanPulse)
open SingleControl.Pulse (Slot)
open SingleControl.Pulse.Cartesian.Flux (times)
open scoped Topology

variable {T h t : ℝ} {κ : Type} [Fintype κ] {m : ℕ}
  {p : κ × Fin m → Slot} {η : Type} [Fintype η]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weight_on (c : Cells T h p) (u : κ × Fin m → ℝ) {k : κ} (ht : t ∈ c.interval k) :
    weight c u t = ∑ i : Fin m, u (k,i) := by
  classical
  rw [weight,Fintype.sum_prod_type,Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun _ _ => indicator_of_mem ht _
  · intro j _ hj
    exact Finset.sum_eq_zero fun _ _ => indicator_of_notMem
      (fun h => disjoint_left.mp (c.disjoint hj) h ht) _
  · exact fun hk => (hk (Finset.mem_univ k)).elim

theorem weight_off (c : Cells T h p) (u : κ × Fin m → ℝ) (ht : ∀ k, t ∉ c.interval k) :
    weight c u t = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (ht i.1) _

theorem drift_off (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ) (y : E)
    (e : η → E) (w : η → κ × Fin m → ℝ) (ht : ∀ k, t ∉ c.interval k) :
    drift c σ y e w t = 0 := by
  simp [drift,weight_off c _ ht]

/-- The contribution of each slot is its integrated pulse plus the
mesh size times its displacement field. -/
def moment (p : κ × Fin m → Slot) (h : ℝ) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) (k : κ) : E :=
  ∑ i : Fin m, ((∫ r in times (p (k,i)).stop (p (k,i)).r, σ (k,i) r) • y +
    h • ∑ j, w j (k,i) • e j)

theorem drift_on (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) {k : κ} (ht : t ∈ c.interval k) :
    h • drift c σ y e w t = moment p h σ y e w k := by
  have hw : (∑ j, weight c (w j) t • e j) = ∑ i : Fin m, ∑ j, w j (k,i) • e j := by
    simp_rw [weight_on c _ ht,Finset.sum_smul]
    exact Finset.sum_comm
  rw [drift,hw,weight_on c _ ht,Finset.sum_smul,smul_add,Finset.smul_sum,Finset.smul_sum,
    moment,Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,meanPulse,mul_div_cancel₀ _ c.step.ne']

/-- A prescribed step function on the cells, extended by zero elsewhere. -/
def CellIdentity (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) (G : Lp E 2 (time T)) : Prop :=
  ∀ᵐ t ∂time T,
    (∀ k, t ∈ c.interval k → h • G t = moment p h σ y e w k) ∧
    ((∀ k, t ∉ c.interval k) → G t = 0)

theorem cell_identity_iff (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) (G : Lp E 2 (time T)) :
    CellIdentity c σ y e w G ↔ G = velocity c σ y e w := by
  constructor
  · intro hg
    apply Lp.ext
    filter_upwards [hg,first c σ y e w] with t ht he
    rw [he]
    by_cases hi : ∃ k, t ∈ c.interval k
    · obtain ⟨k,hk⟩ := hi
      exact smul_right_injective E c.step.ne' ((ht.1 k hk).trans (drift_on c σ y e w hk).symm)
    push Not at hi
    exact (ht.2 hi).trans (drift_off c σ y e w hi).symm
  · rintro rfl
    filter_upwards [first c σ y e w] with t ht
    rw [ht]
    exact ⟨fun _ => drift_on c σ y e w,drift_off c σ y e w⟩

section Sequence
variable {Ω : Set Plane} {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    {P : ∀ n, ι n × Fin m → Slot} {a : ℕ → ℝ} {z : Lp (H Ω) 2 (time T)}
    {G : ℕ → Lp (H Ω) 2 (time T)}

theorem cell_limit (c : ∀ n, Cells T (a n) (P n))
    (σ : ∀ n, ι n × Fin m → ℝ → ℝ) (Y : H Ω) (Z : η → H Ω)
    (w : ∀ n, η → ι n × Fin m → ℝ)
    (hc : ∀ n, CellIdentity (c n) (σ n) Y Z (w n) (G n))
    (hl : Tendsto G atTop (𝓝 z)) :
    ∃ u : Lp (space Y Z) 2 (time T), paths (space Y Z) T u = z ∧
      Tendsto (fun n => velocity (c n) (σ n) (normal Y Z) (generator Y Z) (w n)) atTop (𝓝 u) := by
  apply velocity_limit
  have he : G = fun n => velocity (c n) (σ n) Y Z (w n) :=
    funext fun n => (cell_identity_iff _ _ _ _ _ _).mp (hc n)
  exact he ▸ hl

end Sequence

end SingleControl.ImpulseData.Coordinates
