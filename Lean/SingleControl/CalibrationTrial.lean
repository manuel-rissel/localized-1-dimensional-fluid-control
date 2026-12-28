module
public import SingleControl.CalibrationAngle
public import SingleControl.MeshTarget
public import SingleControl.JointWallAvailable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform passage from kicked families to physical controls -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall SingleControl.Cone.Rough SingleControl.Mesh Planar.ArcControl
open scoped InnerProductSpace
set_option maxHeartbeats 1100000

variable {Ω Γ : Set Plane} {T η ε : ℝ} {c : Arcs Ω Γ} {dom : Domain Ω Γ}
  {Y : H Ω} {φ ψ : ℝ → ℝ} {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {f : C(K,Reset.Drive Ω T)}
  {A : L → ℝ → ℝ} {G : C(L,Signals c T)}

/-- A common choice of trace and normal profile approximating prescribed
kicked endpoints. The accumulated kick primitive is exactly compensated. -/
def Trial (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (X : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T)) (A : L → ℝ → ℝ)
    (Z : K × L → Scalar Ω) (η ε : ℝ) :=
  ∃ n : ℕ, ∃ (τ : Fin n → ℝ) (Q : Scalar Ω →L[ℝ] Scalar Ω)
    (w e η' : ℝ) (U B : L → ℝ → ℝ) (g : C(L,Signals c T)),
    RealizesKicked dom Y φ X f U g τ Q w e B η' ε ∧
    (∀ y, Pulse.primitive (U y) T + n*w = Pulse.primitive (A y) T) ∧
    (∀ y t, n*e + η' + |Pulse.primitive (U y) t - Pulse.primitive (A y) t| < η) ∧
    ∀ k y, ReadsKicked dom Y (X k) (f k) (U y) (g y) τ Q (Z (k,y))

theorem Trial.realizes {Z : K × L → Scalar Ω} {r d : ℝ}
    (u : Trial dom c Y φ X f A Z η r)
    (hz : ∀ k y q, Reads dom Y (X k) (f k) (A y) (G y) q → ‖Z (k,y)-q‖ < d)
    (h : r+d ≤ ε) :
    ∃ B, Realizes dom Y φ X f A G B η ε := by
  obtain ⟨n,τ,Q,w,e,η',U,B,g,⟨hb,he,hp,hr⟩,ht,hs,hw⟩ := u
  refine ⟨B,hb,fun y => (he y).trans (ht y),?_,?_⟩
  · intro y t
    exact (abs_sub_le _ (Pulse.primitive (U y) t) _).trans_lt
      ((add_le_add_left (hp y t) _).trans_lt (hs y t))
  intro k y g' hg z q h₀ h₁
  exact (norm_sub_le_norm_sub_add_norm_sub z (Z (k,y)) q).trans_lt
    ((add_lt_add (hr k y g' hg z _ h₀ (hw k y)) (hz k y q h₁)).trans_le h)

variable {U : Type}

/-- A sequential test for compact families, allowing the selected
parameters to vary at each mesh. -/
def Follows (Z : ℕ → U → Scalar Ω) (R : U → Scalar Ω) : Prop :=
  ∀ (p : ℕ → ℕ), Tendsto p atTop atTop → ∀ k : ℕ → U, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ z : Scalar Ω, Tendsto (fun n => Z (p (φ n)) (k (φ n))) atTop (𝓝 z) ∧
      Tendsto (fun n => R (k (φ n))) atTop (𝓝 z)

theorem Follows.uniform {Z : ℕ → U → Scalar Ω} {R : U → Scalar Ω}
    (h : Follows Z R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, ‖Z n k-R k‖ < ε := by
  by_contra hbad
  have hb (m : ℕ) : ∃ n ≥ m, ∃ k, ε ≤ ‖Z n k-R k‖ := by
    by_contra! hn
    exact hbad (eventually_atTop.mpr ⟨m,hn⟩)
  choose p hp k hk using hb
  obtain ⟨φ,hφ,z,hz,hr⟩ := h p (tendsto_atTop_mono hp tendsto_id) k
  have hd := (hz.sub hr).norm
  rw [sub_self,norm_zero] at hd
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds he)).exists
  exact (hk (φ n)).not_gt hn

theorem realizes_two_limits {Z : K × L → Scalar Ω}
    {W : ℕ → K × L → Scalar Ω} {Q : ℕ → ℕ → K × L → Scalar Ω}
    (hε : 0 < ε)
    (ht : ∀ k y q, Reads dom Y (X k) (f k) (A y) (G y) q → q = Z (k,y))
    (hw : Follows W Z) (hq : ∀ᶠ j in atTop, Follows (Q j) (W j))
    (htest : ∀ᶠ j in atTop, ∀ᶠ n in atTop, Trial dom c Y φ X f A (Q j n) η (ε/3)) :
    ∃ B, Realizes dom Y φ X f A G B η ε := by
  have h : 0 < ε/3 := by positivity
  obtain ⟨j,hj,hj',ht'⟩ := ((hw.uniform h).and (hq.and htest)).exists
  obtain ⟨n,hn,hn'⟩ := ((hj'.uniform h).and ht').exists
  refine hn'.realizes (d := ε/3+ε/3) ?_ (by linarith)
  intro k y q hq
  rw [ht k y q hq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W j (k,y)) _).trans_lt
    (add_lt_add (hn _) (hj _))

end SingleControl.Calibration
