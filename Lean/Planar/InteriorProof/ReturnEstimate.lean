module

public import Planar.InteriorProof.SplitTrack

/-! # A two-passage return with L² approximations -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {dom : Domain Ω Γ} {s S : ℝ} {w v z : X Ω} {Y : Motion Ω} {D : Data Ω}

/-- The first correction returns to the incoming curl. The second
carries the inserted direction from time s to time S. All three
matching conditions are in L², including for rough directions. -/
def ApproxPair (dom : Domain Ω Γ) (Y : Motion Ω) (s S : ℝ) (v z : X Ω) : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ (K : Type) [MetricSpace K] [CompactSpace K]
    (A : C(K,ℝ)) (L : C(K,X Ω)), FiniteCurls L →
    ∀ δ c : ℝ, 0 < δ → 0 < c →
    ∃ Z Z' : Curve Ω K, Accuracy dom ν Y Z 0 S c ∧ Accuracy dom ν Y Z' s S c ∧
      (∀ k, dist (curl Ω (L k)) (Z.q (S,k)).1 ≤ δ) ∧
      (∀ k, dist ((Z.q (s,k)).1 + A k • curl Ω v) (Z'.q (s,k)).1 ≤ δ) ∧
      (∀ k, dist (Z'.q (S,k)).1 (curl Ω (L k) + A k • curl Ω z) ≤ δ)

theorem return_comparison {E : Submodule ℝ (X Ω)} (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (hD : D ∈ valid dom) (hjump : reconstruction dom.curl_bijective D.1 ∈ E)
    (hstart : Available dom E Y 0) (hend : Available dom E Y S)
    (hy : Euler dom Y D 0 S) (hv : v ∈ E)
    (approx : ApproxPair dom Y s S v z) : ProgramComparison E z := by
  intro ν T hν hT F hf K _ _ A
  obtain ⟨a,ha,ha'⟩ := exists_bound Y 0 S
  let C := Real.exp (2*S*a)
  have hC : 0 < C := Real.exp_pos _
  have hp := amp_pos dom
  refine ⟨amp dom*C^2*(‖curl Ω‖+1),by positivity,?_⟩
  intro L hL ε hε
  let δ := ε / (amp dom * (2*C^2+2*C+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : amp dom * (2*C^2+2*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨c,hc,hcost⟩ := total_cost ν hS hT hf hδ
  obtain ⟨Z,Z',hz,hz',hl,hm,hn⟩ := approx ν hν K A L hL δ c hδ hc
  have hsch := scheduled_pair hD hjump hstart hend hν ha hs hf hy ha' hz hz'
  filter_upwards [hcost,(scale_limit T S).eventually hsch,
    (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with b hb' hready hb hbt V
  have hbk : b < T := hbt
  let h := scale T S b
  obtain ⟨r,p,q⟩ := hready (scale_pos hS hbk) b hb (scale_id hS T b)
  have htotal : cost ν h c F b r + cost ν h c F r T ≤ δ^2 := by
    rw [cost_add hb.le p.bounds.1 q.bounds.1 le_rfl hf]
    exact hb'
  have hmatch (k : K) : dist
      (curl Ω ((slice dom Y Z h s + A • ContinuousMap.const K v) k))
      (curl Ω (slice dom Y Z' h s k)) ≤ δ := by
    rw [curl_jump,curl_slice,curl_slice,add_assoc,dist_add_left]
    exact hm k
  obtain ⟨W,hw,he⟩ := split_track dom hν hb hf (p.jump hv A) q hC hδ
    (total_exponent a hS hbk r) htotal L (L + A • ContinuousMap.const K z)
    (fun k => by rw [Curve.curl_state]; exact hl k) hmatch
    (fun k => by rw [curl_jump,Curve.curl_state]; exact hn k) V
  refine ⟨W,hw,?_⟩
  simpa only [hd] using recover dom hC hδ _ _ _ _ he

/-- A return principle requiring only approximate graph solutions,
without a spatial regularity assumption on the incoming direction. -/
theorem transfer (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (hD : D ∈ valid dom) (hjump : reconstruction dom.curl_bijective D.1 ∈ universal w)
    (hstart : Available dom (universal w) Y 0) (hend : Available dom (universal w) Y S)
    (hy : Euler dom Y D 0 S) (hv : v ∈ universal w)
    (approx : ApproxPair dom Y s S v z) : z ∈ universal w :=
  universal_of_comparison dom (return_comparison hS hs hD hjump hstart hend hy hv approx)

end Planar.Interior.Passage
