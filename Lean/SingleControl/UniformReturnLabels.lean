module
public import SingleControl.UniformReturnGain

/-! Compact labels for comparisons only. The net selector has no required
continuity, since it never enters a command. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}
variable {f g u₀ : Family Ω l L R T} {r : ℝ}
variable {V W : Solenoidal Ω} {η : ℝ}

theorem labels (dom : Domain Ω Γ) (l L R T : ℝ) (hB : IsCompact B)
    (hM : 0 < M) (hδ : 0 < δ) :
    ∃ (J : Type) (_m : MetricSpace J) (_c : CompactSpace J) (N A : C(J,ℝ))
      (f : J → Scalar Ω) (j : Labels Ω l L R T J), Continuous f ∧
      (∀ i, l ≤ N i) ∧ Matches j N B M ∧
      ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T, ∀ x ∈ B,
        A (j α q x) = α ∧ dist x.val (curlVelocity dom (f (j α q x))) ≤ δ := by
  classical
  obtain ⟨D,hD,_,hc⟩ := test_net dom hB hδ
  let D' := insert (0 : Data Ω) D
  have hd' : IsCompact D' := hD.insert _
  let : CompactSpace D' := isCompact_iff_compactSpace.mp hd'
  let J := (Icc l L) × (Icc (-M) M) × D'
  let N : C(J,ℝ) := ⟨fun i => i.1.val,continuous_fst.subtype_val⟩
  let A : C(J,ℝ) := ⟨fun i => i.2.1.val,continuous_snd.fst.subtype_val⟩
  let f := fun i : J => i.2.2.val.1
  have he (x : Solenoidal Ω) : ∃ d : D', x ∈ B →
      dist x.val (curlVelocity dom d.val.1) ≤ δ := by
    by_cases hx : x ∈ B
    · obtain ⟨Q,hQ,h⟩ := hc x hx
      exact ⟨⟨Q,mem_insert_of_mem _ hQ⟩,fun _ => h.le⟩
    exact ⟨⟨0,mem_insert _ _⟩,fun h => False.elim (hx h)⟩
  choose d hd using he
  let m := fun α : ℝ => if h : |α| ≤ M then (⟨α,abs_le.mp h⟩ : Icc (-M) M)
    else ⟨0,neg_nonpos.mpr hM.le,hM.le⟩
  let j : Labels Ω l L R T J := fun α q x => (⟨q.ν,q.band⟩,m α,d x)
  refine ⟨J, inferInstance, inferInstance, N,A,f,j,
    continuous_snd.snd.subtype_val.fst,fun i => i.1.property.1,
    fun _ _ _ _ _ => rfl,fun α hα q x hx => ⟨?_,hd x hx⟩⟩
  change (m α).val = α
  simp only [m,dite_eq_left hα]

theorem close_graph (hy : Energy.Path dom Y S) (hs : s ∈ Icc 0 S)
    (h : (V,W) ∈ Energy.Graph (energy Ω) hy hs) (hδ : 0 < δ) :
    ∃ x y : X Ω, Response dom Y s S x y ∧ dist V (energy Ω x) ≤ δ ∧
      dist W (energy Ω y) ≤ δ := by
  obtain ⟨_,⟨x,rfl⟩,he⟩ := Metric.mem_closure_iff.mp h δ hδ
  rw [Prod.dist_eq,max_lt_iff] at he
  exact ⟨x,_,response hy.rich hs x,he.1.le,he.2.le⟩

theorem curl_to_velocity (dom : Domain Ω Γ) {u v : Scalar Ω} (he : dist u v ≤ δ) :
    dist (curlVelocity dom u) (curlVelocity dom v) ≤ ‖curlVelocity dom‖ * δ := by
  rw [dist_eq_norm,← map_sub]
  rw [dist_eq_norm] at he
  exact ((curlVelocity dom).le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem scaled_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {α : ℝ} (hα : |α| ≤ M) (he : dist x y ≤ δ) :
    dist (α • x) (α • y) ≤ M * δ := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  exact mul_le_mul hα he dist_nonneg ((abs_nonneg _).trans hα)

theorem read_curl (dom : Domain Ω Γ) (x : X Ω) :
    curlVelocity dom (curl Ω x) = (energy Ω x).val := by
  change val Ω (reconstruction dom.curl_bijective (curl Ω x)) = _
  rw [reconstruction_curl]
  rfl

end Bounded
end SingleControl.UniformReturn
