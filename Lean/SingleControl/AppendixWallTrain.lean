module
public import SingleControl.AppendixWallInputs

/-! # Uniform convergence for finite trains of distinct physical pulses -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {Y : H (interior A)} {v : H1 (interior A)} {I : S → Inputs (interior A) T}

variable {f : Frame L} {tube : Tube f A E δ} {m n : ℕ} {P : Type} [TopologicalSpace P]
  {χ : Fin m → ℝ → ℝ} {q : Fin m → Switched.Stream} {B : Program P m}
  {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

/-- Physical terminal convergence in X, the H¹ tangent solenoidal space. -/
def Approximates (dom : Domain (interior A) Γ) (s : Switched.Stream) (q : Fin m → Switched.Stream)
    (d : ListData m) (x r : ℝ) (hr : 0 < r) (n : ℕ)
    (a : ℝ → ℝ) (g : ℝ → Plane → ℝ) (w : Scalar (interior A))
    (F : Lp (H (interior A)) 2 (time T)) (z : X (interior A)) (ε : ℝ) : Prop :=
  let p := d.slots (n := n) x r hr
  let sol := Planar.WallData.Solution dom 1 T F (normalSignal dom s (a+train p))
    (excitation g p (fun i => q i.2)) w
  (∃ W D u, sol W D u) ∧ ∀ W D u, sol W D u →
    ‖reconstruction dom.curl_bijective (W T) - z‖ < ε

theorem Ready.convergence [CompactSpace S] (H : Ready dom h w F (v.val 0) N I)
    (tube : Tube f A E δ) (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (hm : Cone.Passive.Field M (Extension.field s.ψ))
    (hw : ∀ j t, (q j).ψ (f.point t) = χ j t)
    (hφ : ∀ j, ContDiff ℝ ∞ (χ j)) (hper : ∀ j, Function.Periodic (χ j) L)
    (hs : ∀ k, Solvable f A (Extension.field s.ψ) (B.data (π k)) χ δ)
    (hg : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2)) (hπ : Continuous π)
    (hx : 0 ≤ x) (hb : 0 < b) (hy : y < b) (ht : b < T) (hε : 0 < ε)
    (l : VelocityInterpolation (interior A) K)
    (hz : Continuous Z)
    (he : ∀ k, Target tube (Extension.field s.ψ) χ (B.data (π k)) x y l (I k) (Z k)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (hr : 0 < r) (n : ℕ), x + n*r = y → ∀ k,
      Approximates dom s q (B.data (π k)) x r hr n (a k) (g k) (w k) (F k) (Z k) ε := by
  obtain ⟨C,hC,hp⟩ := uniform_packets tube dom hm.smooth (v.val 0) hφ hper q B
  obtain ⟨A₀,ha,hA⟩ := h.uniform dom
  obtain ⟨X₀,hX,hF⟩ := force_bound h dom H.family.body B.base.coefficient
  have hQ : 0 ≤ quota dom (v.val 0) A₀ C T X₀ := le_max_left _ _
  have hu := tube.uniform_terminal (B := B) (lift := v.val 0) (Δ := T) dom hm.smooth
    hφ hper hs hg hπ H.family H.admissible hz he hx hb hy ht (by simpa using hx)
    hC H.nonneg hQ hε
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, B.base.Fine r := by
    have h₂ : 0 < 1 / (2 * ((m:ℝ)+1)) := by positivity
    have h₃ : Tendsto (fun r : ℝ => r*(B.base.G+1)^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const ((B.base.G+1)^2)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [h₃.eventually (gt_mem_nhds h₂),Ioo_mem_nhdsGT zero_lt_one] with r hm hh
    exact ⟨hh.2.le,hm.le⟩
  filter_upwards [hu,hp,h₁] with r hu' hp' hf
  intro hr n hn k
  have ha' : Continuous (a k) := h.amplitude.comp (continuous_const.prodMk continuous_id)
  have hE := experiment (d := B.data (π k)) (n := n) (hr := hr) tube hc hv hm hw (hb.trans ht)
    hf hx (hn.le.trans (hy.trans ht).le) (h.smooth k) ha' (H.velocity k)
    (fun t ht => (hA k t ht).1) (fun t ht => (hA k t ht).2.1)
    (fun t ht => (hA k t ht).2.2) H.lift (H.body k) (H.load k) (H.initial k)
    hC H.nonneg ha hX (hF k) (hp' hr x n (π k))
  rw [← H.force k]
  exact ⟨hE.1,fun W D u hr' => hu' hr n hn k (W T) (hE.2 W D u hr')⟩

end SingleControl.AppendixWall
