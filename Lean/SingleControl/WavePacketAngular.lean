module
public import SingleControl.WavePacketFourier
public import SingleControl.WavePacketRolle
public import SingleControl.WavePacketSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous angular approximation, including depth derivatives -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Function
open scoped ContDiff

variable {H A F : Ham} {R δ : ℝ}

/-- The depth derivative commutes with evaluation at a fixed angle. -/
theorem jet_row_apply (H : Ham) (j : ℕ) (x : ℝ) :
    jet 0 j H x = (deriv^[j]) (H x) := by
  unfold jet
  simp only [iterate_zero_apply]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact congrArg deriv ih

theorem jet_row_second (h : Smooth H) (j : ℕ) :
    jet 0 j (dx (dx H)) = jet 2 j H := by
  change (dd^[j]) (dx (dx H)) = dx (dx ((dd^[j]) H))
  rw [row_dx h.dx,row_dx h]

/-- Integrate the finite angular sampling formula twice, one summand at a
time. A single series matches the full depth trace at angle zero. For each
depth derivative the residual term C is independent of the angle. -/
theorem integrate_samples (h : Smooth H) (hz : ∀ x D, R ≤ D → H x D = 0)
    (ha : Smooth A) (hza : ∀ x D, R ≤ D → A x D = 0)
    {n : ℕ} (s : Fin n → ℝ) {p : Fin n → ℝ → ℝ} (ht : ∀ i, Trig (p i)) (S : Finset (Fin n)) :
    ∃ (F : Ham) (C : ℕ → ℝ → ℝ), Fourier F ∧ F 0 = H 0 ∧
      (∀ D, H 0 D = 0 → (∀ x, A x D = 0) → ∀ x, F x D = 0) ∧
      ∀ j x D, jet 2 j F x D = (∑ i ∈ S, p i x * jet 0 j A (s i) D) - C j D := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,fun _ _ => 0,Fourier.basic (Trig.const 1) (h.vertical 0)
      ⟨R,hz 0⟩,by funext D; simp [tensor],fun D h0 _ x => by simp [tensor,h0],
      fun j x D => ?_⟩
    rw [jet_tensor]
    simp [tensor,Function.iterate_succ_apply']
  | @insert i S hi ih =>
    obtain ⟨G,C,hg,h₀,hzG,he⟩ := ih
    obtain ⟨u,c,hu,hu₀,hdu⟩ := (ht i).twice
    have hf := Fourier.basic hu (ha.vertical (s i)) ⟨R,hza (s i)⟩
    refine ⟨_,fun j D => c * jet 0 j A (s i) D + C j D,hf.add hg,?_,?_,?_⟩
    · funext D
      simp [tensor,hu₀,h₀]
    · intro D h0 hA x
      simp [tensor,hA,hzG D h0 hA x]
    intro j x D
    rw [jet_add hf.smooth hg.smooth,Pi.add_apply,Pi.add_apply,he,Finset.sum_insert hi,jet_tensor]
    change deriv (deriv u) x * (deriv^[j]) (A (s i)) D + _ = _
    rw [hdu,← jet_row_apply]
    ring

/-- Periodicity estimates the discarded constant separately in each row.
In particular, no derivative of a depth-dependent error bound is needed. -/
theorem angular_recovery (h : Smooth H) (hp : Periodic H (2 * Real.pi))
    (hf : Fourier F) (h₀ : F 0 = H 0) (hd : 0 < δ) (j : ℕ) (D : ℝ)
    (c : ℝ) (hb : ∀ x, |jet 2 j H x D - jet 2 j F x D - c| ≤ δ) (i : ℕ) (hi : i ≤ 2)
    (x : ℝ) :
    |jet i j H x D - jet i j F x D| ≤ (2*Real.pi+1)^2 * (2*δ) := by
  let f := fun u => jet 0 j (H-F) u D
  have hs : ContDiff ℝ ∞ f := (smooth_jet (h.sub hf.smooth) 0 j).horizontal D
  have hper : Periodic f (2 * Real.pi) := by
    intro u
    simp only [f,jet_row_apply,Pi.sub_apply,hp u,hf.periodic u]
  have hbase : f 0 = 0 := by
    unfold f
    rw [jet_sub h hf.smooth]
    simp only [Pi.sub_apply,jet_row_apply,h₀,sub_self]
  have hb' (u : ℝ) : |deriv (deriv f) u - c| ≤ δ := by
    change |jet 2 j (H-F) u D - c| ≤ δ
    rw [jet_sub h hf.smooth]
    exact hb u
  obtain ⟨h₁,h₂,h₃⟩ := periodic_estimate hs hper hbase hd hb' x
  change |(jet i j H - jet i j F) x D| ≤ _
  rw [← jet_sub h hf.smooth]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃

/-- A finite series can retain the exact trace at angle zero and every
depth on which the target vanishes identically. The bounds include all
nine partial derivatives of rectangular order at most (2,2). -/
theorem angular_approx_rect (h : Smooth H) (hp : Periodic H (2 * Real.pi))
    (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ F, Fourier F ∧ F 0 = H 0 ∧ (∀ D, (∀ x, H x D = 0) → ∀ x, F x D = 0) ∧
      ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → ∀ x D : ℝ, 0 ≤ D →
        |jet i j H x D - jet i j F x D| ≤ ε := by
  let d := ε / ((2*Real.pi+1)^2 * 2)
  have hd : 0 < d := by unfold d; positivity
  have heq : (2*Real.pi+1)^2 * (2*d) = ε := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  have hpa := dx_periodic h.dx (dx_periodic h hp)
  have hza := dx_tail (dx_tail hz)
  obtain ⟨n,s,p,ht,he'⟩ := sample_rows h.dx.dx hpa hr hza hd
  obtain ⟨F,C,hf,h₀,hzF,hjF⟩ := integrate_samples h hz h.dx.dx hza s ht Finset.univ
  refine ⟨F,hf,h₀,?_,?_⟩
  · intro D hD
    have hv (G : Ham) (hG : ∀ x, G x D = 0) (x : ℝ) : dx G x D = 0 := by
      have hzero : (fun y => G y D) = fun _ => (0:ℝ) := funext hG
      simp [dx,hzero]
    exact hzF D (hD 0) (hv _ (hv _ hD))
  · intro i j hi hj x D hD
    refine (angular_recovery h hp hf h₀ hd j D (C j D) ?_ i hi x).trans_eq heq
    intro u
    rw [hjF,sub_sub,sub_add_cancel,← jet_row_second h]
    exact he' j hj u D hD

theorem angular_approx (h : Smooth H) (hp : Periodic H (2 * Real.pi))
    (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ F, Fourier F ∧ Close ε H F := by
  obtain ⟨F,hf,_,_,hb⟩ := angular_approx_rect h hp hr hz he
  exact ⟨F,hf,fun i j hij => hb i j (by omega) (by omega)⟩

end SingleControl.WavePacket
