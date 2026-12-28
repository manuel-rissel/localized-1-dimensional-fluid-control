module
public import SingleControl.SeparateRigidity
public import SingleControl.SeparateHopfPacket

/-! # Distinguishing the analytic family from packet availability -/

@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary.Spatial Planar.ArcControl SingleControl.Inlet
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t : ℝ}
    {I : Set ℝ} (dom : LocalizedBoundary.Domain Ω Γ)

/-- Signed availability follows by testing the two coefficients
separately. No closure of the available set under negation is used. -/
theorem signs_of_level_traces {A : Set (ℝ → ℝ)}
    (ha : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → tsupport q ⊆ I →
      (fun s => p.u s * q (p.u s)) ∈ A) (q : Level I) :
    q.signal p ∈ A ∧ -q.signal p ∈ A := by
  refine ⟨ha q.q q.smooth q.localizes,?_⟩
  have hn := ha (-q.q) q.smooth.neg (by rw [tsupport_neg]; exact q.localizes)
  have he : -q.signal p = (fun s => p.u s * (-q.q) (p.u s)) := by
    funext s
    simp only [Pi.neg_apply,Level.signal,mul_neg]
  rw [he]
  exact hn

/-- Only packets for the initial weight and X classes are requested.
The output retains the original branch labels, and both signs of each
input of every selected bracket are available. -/
theorem permitted_separation (B : Band p t) (A : Set (ℝ → ℝ))
    (hadd : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) (hzero : (0 : ℝ → ℝ) ∈ A)
    (hpacket : BasePackets B (Y dom p) A) :
    ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Ioo B.low B.high ∧
      ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo u v ∧
        ∃ L : Finset (Probe (Ioo u v)), (∀ k ∈ L, Probe.permitted p A k) ∧ ∀ i j,
          (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
          ∀ s ∈ Ioo l r, B.Tied i j (Y dom p) (V dom p) L s → i = j := by
  obtain ⟨u,v,huv,hi,ha⟩ := base_level_traces B (Y_continuous dom p).continuousOn
    A hadd hzero hpacket
  have hp : Ioo u v ⊆ Ioi 0 := fun _ h => B.positive.trans (hi h).1
  obtain ⟨l,r,hlr,hs,L,h⟩ := positive_subband dom B huv hi
  exact ⟨u,v,huv,hi,l,r,hlr,hs,L,
    fun k _ => Probe.permitted_of_signals hp (signs_of_level_traces ha) k,h⟩

end SingleControl.Separate
