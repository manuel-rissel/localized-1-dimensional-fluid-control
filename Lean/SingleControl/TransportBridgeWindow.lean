module
public import SingleControl.TransportBridgeData
public import SingleControl.MeshCoast

/-! # Asymmetric primitive bounds and compact terminal operations -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω}

/-- A terminal unbalanced signal has the specified total and a tighter
upper bound, which is independent of the length of the outflow. -/
structure Window (a b L η : ℝ) (α : ℝ → ℝ) : Prop where
  piece : Piece a b (-L) (L+η) α
  upper : ∀ t ∈ Icc 0 b, Pulse.primitive α t ≤ η

theorem Window.balanced (h : Window a b 0 (η/2) α) (hη : 0 < η) :
    Admissible b a η α :=
  h.piece.balanced (neg_zero) (by simpa using half_lt_self hη)

theorem Window.of_admissible (h : Admissible b a η α) : Window a b 0 η α := by
  refine ⟨by simpa using Piece.of_admissible h,fun t ht => ?_⟩
  exact (le_abs_self _).trans (h.small t ht).le

theorem Window.earlier (h : Window b T L η α) (hab : a ≤ b) : Window a T L η α :=
  ⟨{h.piece with support := h.piece.support.trans (Ioo_subset_Ioo_left hab)},h.upper⟩

theorem Window.coast (h : Window a b L η α) (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : b ≤ T) : Window a T L η α := by
  refine ⟨by simpa using h.piece.add (Mesh.empty_piece b T) ha hab ht,?_⟩
  intro t ht'
  rcases le_total t b with htb | htb
  · exact h.upper _ ⟨ht'.1,htb⟩
  rw [h.piece.post htb,← h.piece.total]
  exact h.upper _ ⟨ha.trans hab,le_rfl⟩

theorem Window.scale (h : Window (ν*a) (ν*b) L η α) (hν : 0 < ν) :
    Window a b L η (amplitude ν α) := by
  have hc := IsCompact.image (s := tsupport α) h.piece.compact
    (continuous_id.div_const ν : Continuous (fun t : ℝ => t/ν))
  have hi : (fun t => t/ν) '' Ioo (ν*a) (ν*b) ⊆ Ioo a b := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(lt_div_iff₀' hν).mpr ht.1,(div_lt_iff₀' hν).mpr ht.2⟩
  have he (t) : Pulse.primitive (amplitude ν α) t = Pulse.primitive α (ν*t) :=
    Pulse.rescale_primitive hν α t
  have hm : MapsTo (fun t => ν*t) (Icc 0 b) (Icc 0 (ν*b)) :=
    fun _ ht => ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
  refine ⟨⟨contDiff_const.mul (h.piece.smooth.comp (contDiff_const.mul contDiff_id)),
    hc.of_isClosed_subset (isClosed_tsupport _) (amplitude_support hν (Subset.refl _)),
    (amplitude_support hν h.piece.support).trans hi,(he b).trans h.piece.total,?_⟩,?_⟩
  · intro t ht
    rw [he]
    exact h.piece.bound _ (hm ht)
  intro t ht
  rw [he]
  exact h.upper _ (hm ht)

/-- A common short update restricted to a strictly positive start time.
The case L = 0 includes all the Hamiltonian updates. -/
def Short (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (Q : Scalar Ω →L[ℝ] Scalar Ω) (L : ℝ) : Prop :=
  ∀ {a d T η ε : ℝ}, 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
    ∃ r ∈ Ico 0 d, ∃ β, Window a (a+r) L η β ∧
      ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+r) (F k) β
        (recover dom (X k)) (Z k) ∧ ‖Z k - Q (X k)‖ < ε

theorem of_quick (h : Quick dom c Y φ Q) : Short dom c Y φ Q 0 := by
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  obtain ⟨r,hr,β,hβ,hZ⟩ := h T a d η ε ha hd ht hη he K X F
  exact ⟨r,hr,β,Window.of_admissible hβ,hZ⟩

end SingleControl.TransportBridge
