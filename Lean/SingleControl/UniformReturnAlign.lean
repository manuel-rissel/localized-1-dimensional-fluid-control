module
public import SingleControl.UniformReturnLabels

/-! Match the comparison sheets to the incoming and outgoing energy data,
with the inserted impulse equal to the actual energy-space direction. -/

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

def Aligned (dom : Domain Ω Γ) (j : Labels Ω l L R T J) (B : Set (Solenoidal Ω))
    (M s S η : ℝ) (Z Z' : Curve Ω J) (V W : Solenoidal Ω) : Prop :=
  ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T, ∀ x ∈ B,
    dist x (target dom j Z S α q x) ≤ η ∧
    dist (target dom j Z s α q x + α • V) (target dom j Z' s α q x) ≤ η ∧
    dist (target dom j Z' S α q x) (x + α • W) ≤ η

theorem align (hy : Energy.Path dom Y S) (hs : s ∈ Icc 0 S)
    (hg : (V,W) ∈ Energy.Graph (energy Ω) hy hs)
    (hB : IsCompact B) (hM : 0 < M) (hl : 0 < l) (hη : 0 < η)
    (hc : 0 < c) (L R T : ℝ) :
    ∃ (J : Type) (_m : MetricSpace J) (_j : CompactSpace J) (N : C(J,ℝ))
      (Z Z' : Curve Ω J) (j : Labels Ω l L R T J),
      (∀ i, l ≤ N i) ∧ Matches j N B M ∧
      Accurate dom N Y Z 0 S c ∧ Accurate dom N Y Z' s S c ∧
      Aligned dom j B M s S η Z Z' V W := by
  let δ := η / (‖curlVelocity dom‖ + M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (‖curlVelocity dom‖ + M + 1) * δ = η := mul_div_cancel₀ _ (by positivity)
  obtain ⟨X₀,Y₀,hr,hx,hy'⟩ := close_graph hy hs hg hδ
  obtain ⟨J,mJ,cJ,N,A,f,j,hf,hn,hj,hA⟩ := labels dom l L R T hB hM hδ
  obtain ⟨Z,Z',hz,hz',h₀,h₁,h₂⟩ :=
    correctors hy.rich hs hr N A (fun i => hl.trans_le (hn i)) hf hδ hc
  refine ⟨J,mJ,cJ,N,Z,Z',j,hn,hj,hz,hz',fun α hα q x hxb => ?_⟩
  let i := j α q x
  obtain ⟨ha,hb⟩ := hA α hα q x hxb
  have hstart := curl_to_velocity dom (h₀ i)
  have hmid := curl_to_velocity dom (h₁ i)
  have hstop := curl_to_velocity dom (h₂ i)
  change A i = α at ha
  rw [map_add,map_smul,ha,read_curl] at hmid hstop
  refine ⟨?_,?_,?_⟩
  · change dist x.val (curlVelocity dom (Z.q (S,i)).1) ≤ η
    refine (dist_triangle _ (curlVelocity dom (f i)) _).trans ((add_le_add hb hstart).trans ?_)
    linarith only [he,mul_pos hM hδ]
  · change dist (view dom (Z.q (s,i)) + α • V) (view dom (Z'.q (s,i))) ≤ η
    refine (dist_triangle _ (view dom (Z.q (s,i)) + α • energy Ω X₀) _).trans ?_
    rw [dist_add_left]
    refine (add_le_add (scaled_dist hα hx) hmid).trans ?_
    linarith only [he,hδ]
  · change dist (curlVelocity dom (Z'.q (S,i)).1) (x.val + α • W.val) ≤ η
    refine (dist_triangle _ (curlVelocity dom (f i) + α • (energy Ω Y₀).val) _).trans ?_
    refine (add_le_add hstop ((dist_add_add_le _ _ _ _).trans ?_)).trans
      (show ‖curlVelocity dom‖*δ+(δ+M*δ) ≤ η by linarith only [he])
    rw [dist_comm _ x.val,dist_comm _ (α • W.val)]
    exact add_le_add hb (scaled_dist hα hy')

end Bounded
end SingleControl.UniformReturn
