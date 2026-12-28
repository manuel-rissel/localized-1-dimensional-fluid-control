module
public import SingleControl.SignedRealizationFamily

/-! # Signed arclength traces and branch pullbacks -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

theorem Window.primary (q : Window B U u) (e : Persistent dom B F U)
    (j : Inlet.Fibre p t) [Live I B j U] : (q.data e j).C j :=
  (q.class_iff e j j).mpr ⟨rfl,rfl,fun _ _ => rfl⟩

theorem copy_shift [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (θ : ℝ)
    (hi : (q.data e j).C i) (hv : v ∈ q.levels) :
    Aligned.branch θ B i v = copySign B j i u * Aligned.branch θ B j v +
      (Aligned.branch θ B i u - copySign B j i u * Aligned.branch θ B j u) := by
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid ((class_eq e q).mp hi)
  unfold Aligned.branch
  rw [hd.offset v hv,hd.offset u q.mem]
  ring

theorem copy_slope [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hi : (q.data e j).C i) (hv : v ∈ q.levels) :
    |deriv (fullTrace f θ p.u) (Aligned.branch θ B i v)| =
      |deriv (fullTrace f θ p.u) (Aligned.branch θ B j v)| := by
  have hn := e.inside (q.sub hv)
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid ((class_eq e q).mp hi)
  rw [branch_slope a hn,branch_slope a hn,hd.slope v hv]
  rcases hd.orientation with h|h <;> simp [h]

theorem copy_profile [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hi : (q.data e j).C i) (hv : v ∈ q.levels) :
    fullTrace f θ I.φ (Aligned.branch θ B i v) =
      copySign B j i u * fullTrace f θ I.φ (Aligned.branch θ B j v) := by
  have hn := e.inside (q.sub hv)
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid ((class_eq e q).mp hi)
  rw [Aligned.branch,Aligned.branch,a.exact_trace (Aligned.interior B i hn),
    a.exact_trace (Aligned.interior B j hn),hd.trace v hv]

def testTrace (f : Frame L) (θ : ℝ) (dom : Domain Ω Γ) (B : Inlet.Band p t)
    (F : Finset (Probe I)) (j : Inlet.Fibre p t) (u : ℝ)
    (ψ : ℝ → ℝ) := fullTrace f θ (copies dom B F j u ψ)

theorem copy_values [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (i : Inlet.Fibre p t) (hv : v ∈ q.levels) :
    ((q.data e j).C i →
      testTrace f θ dom B F j u ψ (Aligned.branch θ B i v) = copySign B j i u * ψ (B.a j v)) ∧
    (¬ (q.data e j).C i →
      testTrace f θ dom B F j u ψ (Aligned.branch θ B i v) = 0) := by
  have he := (stable_window e q j).values hp i hv
  have hi := (class_eq (i := j) (j := i) e q).trans (mem_tied.trans
    (e.tied j i u (q.sub q.mem) v (q.sub hv)))
  rw [testTrace,Aligned.branch,a.exact_trace (Aligned.interior B i (e.inside (q.sub hv)))]
  refine ⟨fun h => ?_,he.2 ∘ mt hi.mpr⟩
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid ((class_eq e q).mp h)
  rw [he.1 (hi.mp h),show copySign B j i v = copySign B j i u from hd.sign v hv]

theorem copy_self (q : Window B U u) (e : Persistent dom B F U)
    (j : Inlet.Fibre p t) [Live I B j U] : copySign B j j u = 1 := by
  have hn := e.inside (q.sub q.mem)
  have hne := B.regular u hn (B.a j u) (B.right u hn j)
  rw [copySign,div_self hne,Real.sign_of_pos zero_lt_one]

theorem copy_support (q : Window B U u) (e : Persistent dom B F U)
    (f : Frame L) (θ : ℝ) (hk : K ⊆ q.levels) (hp : tsupport ψ ⊆ B.a j '' K)
    (hs : testTrace f θ dom B F j u ψ s ≠ 0) :
    fullTrace f θ p.u s ∈ K := by
  by_contra hn
  apply hs
  unfold testTrace fullTrace copies
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hz
  obtain ⟨v,hv,he⟩ := hp (subset_tsupport _ (right_ne_zero_of_mul hz))
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid hi
  rw [(stable_window e q j).offset hi (hk hv)] at he
  unfold fromBranch at he
  have hne : copySign B j i u ≠ 0 := by rcases hd.orientation with h|h <;> simp [h]
  have hh := sub_left_inj.mp (mul_left_cancel₀ hne (add_left_cancel he))
  have h := B.right _ (e.inside (q.sub (hk hv))) i
  rw [hh] at h
  exact hn (show p.u (label f θ s) ∈ K by rwa [label,h])

theorem copy_smooth (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hs : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (testTrace f θ dom B F j u ψ) :=
  a.smooth _ ((stable_window e q j).trace hs hp)

end

end SingleControl.SignedRealization
