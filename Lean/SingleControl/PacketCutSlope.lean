module
public import SingleControl.WavePacketTrack
import Mathlib.Tactic.FieldSimp

/-! # A direction and a thick corridor chosen before rescaling -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Filter Metric
open scoped Topology

abbrev Pt := ℝ × ℝ

variable {J : Type} [Finite J] {d θ r : ℝ} {x y : Pt}

theorem coords (h : dist x y ≤ r) : |x.1-y.1| ≤ r ∧ |x.2-y.2| ≤ r := by
  simpa only [Prod.dist_eq,Real.dist_eq,max_le_iff] using h

theorem scale_dist (ht : 0 < θ) (x y : Pt) :
    dist (θ • x) (θ • y) = θ * dist x y := by
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]

theorem small_linear (a : ℝ) (hd : 0 < d) : ∀ᶠ s : ℝ in 𝓝[>] 0, s*a < d := by
  have h : Tendsto (fun s : ℝ => s*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)).mul_const a)
  exact h.eventually (gt_mem_nhds hd)

/-- Exclude slopes, including the vertical slope when necessary. Equal
depths at distinct angles never give a forbidden slope. -/
theorem free_slope (hd : 0 < d) (x : Pt) (Z : J → Pt) :
    ∃ a ∈ Ioo (0:ℝ) d, ∀ j, Z j ≠ x → ∀ s : ℝ, x + s • (a,d) ≠ Z j := by
  let f (j : J) := ((Z j).1-x.1)*d/((Z j).2-x.2)
  obtain ⟨a,ha,h⟩ := (Ioo_infinite hd).exists_notMem_finite (finite_range f)
  refine ⟨a,ha,?_⟩
  intro j hj s he
  have hs : s ≠ 0 := by rintro rfl; simp at he; exact hj he.symm
  apply h
  refine ⟨j,?_⟩
  simp only [f,← he,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,add_sub_cancel_left]
  field_simp

/-- The compact segment and every pair of distinct centres have
positive margins, even if every centre happens to coincide. -/
theorem corridor (hd : 0 < d) (x : Pt) (Z : J → Pt) :
    ∃ a ∈ Ioo (0:ℝ) d, ∃ r ∈ Ioo (0:ℝ) (d/16),
      (∀ j, Z j ≠ x → ∀ s ∈ Icc (0:ℝ) 1, 4*r < dist (x + s • (a,d)) (Z j)) ∧
      ∀ i j, Z i ≠ Z j → 4*r < dist (Z i) (Z j) := by
  obtain ⟨a,ha,h⟩ := free_slope hd x Z
  have hc : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, Z j ≠ x →
      ∀ s ∈ Icc (0:ℝ) 1, 4*r < dist (x + s • (a,d)) (Z j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : Z j = x
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (f := fun s : ℝ => dist (x + s • (a,d)) (Z j)) (by fun_prop)
    filter_upwards [small_linear 4 (dist_pos.mpr (h j hj t))] with r hr
    exact fun _ s hs => (mul_comm (4:ℝ) r ▸ hr : 4*r < _).trans_le (ht hs)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, Z i ≠ Z j → 4*r < dist (Z i) (Z j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hj : Z i = Z j
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    filter_upwards [small_linear 4 (dist_pos.mpr hj)] with r hr
    exact fun _ => by rwa [mul_comm]
  obtain ⟨r,hr,hs,hp'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (show 0 < d/16 by positivity))).and (hc.and hp)).exists
  exact ⟨a,ha,r,hr,hs,hp'⟩

end SingleControl.PacketCut
