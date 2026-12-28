module
public import SingleControl.TraceTransportTwo

/-! # Uniform variation of reciprocal slopes along surviving trajectories -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff


open SingleControl.CollarWave SingleControl.SignedRealization
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open WavePacket WavePacket.Word Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
  {C M N ε r : ℝ} {x y : Plane} {w : Wall L U}
  {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t} {T : ℝ}
  {q : SignedRealization.Window B U u} {e : SignedRealization.Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}
  {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)}
  {r₀ : ℝ} {o : OutsideData m q e a r₀}


variable {S : Set Plane} {G : Plane → Plane} {v' d' : ℝ}

theorem level_extension (a : Aligned f c θ) (band : CollarWave.Band f Ω E δ R)
    (B : Inlet.Band p t) (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ i, ∀ v ∈ U, ∀ d ∈ Ioo 0 (R/4),
      ψ (site B i v d) = v := by
  let z : CollarWave.Scale L := ⟨fun _ => 1,fun _ => zero_lt_one,contDiff_const,fun _ => rfl⟩
  obtain ⟨P⟩ := projection_exists band (a.standard B ho hs) z
  refine ⟨fun x => (P.P x).1,P.smP.fst,?_⟩
  intro i v hv d hd
  have hd' : |d| < R/4 := (abs_of_pos hd.1).trans_lt hd.2
  dsimp only
  rw [← a.site B i (hs hv),P.phase _ _ hd']
  exact a.speed B ho hs i hv

theorem reciprocal_control (a : Aligned f c θ) (band : CollarWave.Band f Ω E δ R)
    (q : SignedRealization.Window B U u) (e : SignedRealization.Persistent dom B F U)
    (hT : 0 < T) (N : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {S : Set Plane} {G : Plane → Plane}, Calibration.Moves (closure Ω) S G h N →
    ∀ i, ∀ v ∈ q.levels, ∀ d ∈ Ioo 0 (R/4), site B i v d ∈ S →
    ∀ v' ∈ q.levels, ∀ d' ∈ Ioo 0 (R/4), site B i v' d' = G (site B i v d) →
      |1 / (|deriv p.u (B.a i v')|) - 1 / (|deriv p.u (B.a i v)|)| ≤ T := by
  obtain ⟨ψ,hψ,he⟩ := level_extension a band B isOpen_Ioo (q.sub.trans e.inside)
  obtain ⟨R₁,hR⟩ := dom.bounded.closure.subset_closedBall (0 : Plane)
  obtain ⟨D,hD⟩ := hψ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) R₁) (isCompact_closedBall _ _)
  have hf := reciprocal_uniform B isCompact_Icc (q.inside.trans e.inside) hT (D*N)
  filter_upwards [hf] with h hr S G hG i v hv d hd hx v' hv' d' hd' he'
  apply hr i _ (Ioo_subset_Icc_self hv) _ (Ioo_subset_Icc_self hv')
  have h₁ := hD.dist_le_mul _ (hR (interior_subset (hG.subset hx))) _
    (hR (interior_subset (hG.stays hx)))
  rw [he i _ hv d hd,← he',he i _ hv' d' hd',Real.dist_eq,he',dist_comm,dist_eq_norm] at h₁
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (hG.bound _ hx) D.coe_nonneg)

theorem depth_estimate {V Z : ℝ} (hh : 0 < h) (hT : 0 < T) (hl : 0 < l)
    (hM : 0 ≤ M) (hz : l ≤ Z) (hr : |1/Z-1/V| ≤ T)
    (hx : |Z*d'/h-1| ≤ T*M) :
    |d'-h*(1/V)| ≤ (M/l+1)*T*h := by
  have hp := hl.trans_le hz
  have he : d'-h*(1/Z) = (Z*d'/h-1)/Z*h := by field_simp
  have ha : |d'-h*(1/Z)| ≤ T*M/l*h := by
    rw [he,abs_mul,abs_div,abs_of_pos hp,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hx hl hz) hh.le
  have hb : |h*(1/Z)-h*(1/V)| ≤ h*T := by
    rw [← mul_sub,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hr hh.le
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))

end SingleControl.TraceTransport
