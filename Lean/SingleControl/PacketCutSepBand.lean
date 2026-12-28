module
public import SingleControl.PacketCutSep

/-! # Closed subbands, persistent classes and disjoint margins -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Filter Set Metric
open scoped Topology

variable {J P : Type} [Fintype J] [Fintype P] {w : J → ℝ → ℝ}
  {BX : J → ℝ → ℝ × ℝ} {BV : P → J → ℝ → ℝ × ℝ}
  {U : Set ℝ} {a t₀ ρ : ℝ} {b : P → ℝ}

theorem closed_subband {Q : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝 t₀, Q t) :
    ∃ l r, l < t₀ ∧ t₀ < r ∧ ∀ t ∈ Icc l r, Q t := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc] at hs
  exact ⟨_,_,sub_lt_self _ hr,lt_add_of_pos_right _ hr,fun _ ht => hs ht⟩

theorem drift_variation (a : ℝ) (b : P → ℝ) (hX : ∀ j, ContinuousAt (BX j) t₀)
    (hV : ∀ p j, ContinuousAt (BV p j) t₀) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝 t₀, ∀ j, dist (drift BX BV a b j t) (drift BX BV a b j t₀) < ρ := by
  refine eventually_all.mpr fun j => ?_
  exact (drift_continuousAt (a := a) (b := b) (hX j) (fun p => hV p j)).tendsto.eventually
    (ball_mem_nhds _ hρ)

theorem persistent_at {Q : ℝ → Prop} (ht₀ : t₀ ∈ U)
    (h : (∀ t ∈ U, Q t) ∨ ∀ t ∈ U, ¬ Q t) {t : ℝ} (ht : t ∈ U) :
    Q t ↔ Q t₀ := by
  rcases h with h|h
  · exact iff_of_true (h t ht) (h t₀ ht₀)
  · exact iff_of_false (h t ht) (h t₀ ht₀)

/-- Distinct tied-weight tuples have disjoint closed discs, with one common
positive radius that works across levels and may be prescribed arbitrarily small.
The pointwise discrimination holds even for two different levels. -/
theorem uniform_margin (ho : IsOpen U) (ht₀ : t₀ ∈ U)
    (hX : ∀ j, ContinuousAt (BX j) t₀) (hV : ∀ p j, ContinuousAt (BV p j) t₀)
    (hW : ∀ i j, EqOn (w i) (w j) U ∨ ∀ t ∈ U, w i t ≠ w j t)
    (hC : ∀ i j, (∀ t ∈ U, Tied w BX BV i j t) ∨ ∀ t ∈ U, ¬ Tied w BX BV i j t)
    (hs : ∀ i j, w i t₀ = w j t₀ →
      (drift BX BV a b i t₀ = drift BX BV a b j t₀ ↔ Tied w BX BV i j t₀))
    (hρ : 0 < ρ) :
    ∃ r ∈ Ioo (0:ℝ) ρ, ∃ l u, l < t₀ ∧ t₀ < u ∧ Icc l u ⊆ U ∧
      (∀ i, ∀ t ∈ Icc l u, dist (drift BX BV a b i t) (drift BX BV a b i t₀) < r) ∧
      ∀ i j, ∀ s ∈ Icc l u,
        (w i s = w j s ↔ w i t₀ = w j t₀) ∧
        (Tied w BX BV i j s ↔ Tied w BX BV i j t₀) ∧
        (w i s = w j s → ¬ Tied w BX BV i j s →
          Disjoint (closedBall (drift BX BV a b i t₀) r)
            (closedBall (drift BX BV a b j t₀) r) ∧
          ∀ t ∈ Icc l u, 2*r < dist (drift BX BV a b i s) (drift BX BV a b j t)) := by
  let v := drift BX BV a b
  have hp : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, v i t₀ ≠ v j t₀ → 4*r < dist (v i t₀) (v j t₀) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : v i t₀ = v j t₀
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    filter_upwards [eventually_lt_nhds (show 0 < dist (v i t₀) (v j t₀)/4 from
      div_pos (dist_pos.mpr he) (by norm_num))] with r hr
    exact fun _ => by linarith
  obtain ⟨r,hr,hp'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hρ)).and
    (hp.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨l,u,hl,hu,h⟩ := closed_subband ((eventually_mem_set.mpr (ho.mem_nhds ht₀)).and
    (drift_variation a b hX hV hr.1))
  refine ⟨r,hr,l,u,hl,hu,fun _ ht => (h _ ht).1,fun i t ht => (h t ht).2 i,?_⟩
  intro i j s hs'
  have hw := persistent_at (Q := fun t => w i t = w j t) ht₀
    ((hW i j).imp_left fun he _ ht => he ht) (h s hs').1
  have hc := persistent_at ht₀ (hC i j) (h s hs').1
  refine ⟨hw,hc,fun he hn => ?_⟩
  have hd := hp' i j (fun eq => hn (hc.mpr ((hs i j (hw.mp he)).mp eq)))
  constructor
  · refine disjoint_left.mpr ?_
    intro z hi hj
    have hi' : dist z (v i t₀) ≤ r := mem_closedBall.mp hi
    have hj' : dist z (v j t₀) ≤ r := mem_closedBall.mp hj
    linarith [dist_triangle_left (v i t₀) (v j t₀) z,hr.1]
  · intro t ht
    change 2*r < dist (v i s) (v j t)
    have hi : dist (v i s) (v i t₀) < r := (h _ hs').2 i
    have hj : dist (v j t) (v j t₀) < r := (h _ ht).2 j
    linarith [dist_triangle (v i t₀) (v i s) (v j t₀),
      dist_comm (v i t₀) (v i s), dist_triangle (v i s) (v j t) (v j t₀)]

omit [Fintype J] in
/-- In the singleton case the decomposition works with zero coefficients.
It also applies to the empty probe family. -/
theorem singleton_discrimination {i₀ : J}
    (h : ∀ j, w j t₀ = w i₀ t₀ → j = i₀) (BX : J → ℝ → ℝ × ℝ)
    (BV : P → J → ℝ → ℝ × ℝ) :
    (∀ j, Tied w BX BV j i₀ t₀ ↔ w j t₀ = w i₀ t₀) ∧
    (∀ j t, drift BX BV 0 0 j t = 0) := by
  refine ⟨fun j => ⟨fun ht => ht.1,fun hw => ?_⟩,by simp [drift]⟩
  rw [h j hw]
  exact ⟨rfl,rfl,fun _ => rfl⟩


/-- One common majorant for each individual vector. Bounding all terms against
this majorant allows the probe legs to use different branches or levels. -/
theorem uniform_separation (w : J → ℝ → ℝ)
    (hX : ∀ j, ContinuousAt (BX j) t₀) (hV : ∀ p j, ContinuousAt (BV p j) t₀)
    {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (B : ℝ → P → ℝ) (hB : ∀ a, 0 < a → a < A → ∀ p, 0 < B a p) :
    ∃ M : ℝ, 0 < M ∧ (∀ᶠ t in 𝓝 t₀, ∀ j, ‖BX j t‖ < M ∧ ∀ p, ‖BV p j t‖ < M) ∧
    ∃ (a : ℝ) (b : P → ℝ), 0 < a ∧ a < A ∧ (∀ p, 0 < b p ∧ b p < B a p) ∧
      a * M < d / 8 ∧ (∑ p, b p * M) < d / 128 ∧
      ∀ i j, w i t₀ = w j t₀ →
        (drift BX BV a b i t₀ = drift BX BV a b j t₀ ↔ Tied w BX BV i j t₀) := by
  have hm : ∀ᶠ M in atTop, ∀ j, ‖BX j t₀‖ < M ∧ ∀ p, ‖BV p j t₀‖ < M :=
    eventually_all.mpr fun j => (eventually_gt_atTop _).and
      (eventually_all.mpr fun p => eventually_gt_atTop _)
  obtain ⟨M,hM,hM'⟩ := ((eventually_gt_atTop 0).and hm).exists
  refine ⟨M,hM,eventually_all.mpr fun j =>
    ((hX j).norm.eventually_lt continuousAt_const (hM' j).1).and
      (eventually_all.mpr fun p =>
        (hV p j).norm.eventually_lt continuousAt_const ((hM' j).2 p)),?_⟩
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have hx : ∀ᶠ u in 𝓝 (0:ℝ), u * M < d / 8 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simp; positivity)
  have hv : ∀ᶠ u in 𝓝 (0:ℝ), (∑ _p : P, u * M) < d / 128 :=
    (continuous_finsetSum _ fun (_ : P) _ =>
      continuous_id.mul (continuous_const (y := M))).continuousAt.eventually_lt
        continuousAt_const (by simp; positivity)
  obtain ⟨u,hu,huA,hux,huv⟩ := (hp.and (((eventually_lt_nhds hA).and
    (hx.and hv)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a,b,ha,hau,hb,he,_⟩ := separate w hX hV hd hu
    (fun a p => min (B a p) u)
    (fun a ha ha' p => lt_min (hB a ha (ha'.trans huA) p) hu)
  refine ⟨a,b,ha,hau.trans huA,fun p => ⟨(hb p).1,lt_of_lt_of_le (hb p).2
    (min_le_left _ _)⟩, (mul_le_mul_of_nonneg_right hau.le hM.le).trans_lt hux,?_,he⟩
  exact (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right ((hb p).2.le.trans (min_le_right _ _)) hM.le).trans_lt huv

end SingleControl.PacketCut
