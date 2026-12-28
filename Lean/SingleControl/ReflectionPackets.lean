module
public import SingleControl.SignedClasses
public import SingleControl.Reflection

/-! # Consequences of signed joint packet separation

The separation hypothesis below is a finite-list PDE assertion. Its
consequences include both the height test and the existence of a pair
indistinguishable by every probe in the absence of local saturation.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open Set Filter Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Inlet SingleControl.Cone.Rough
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {φ Y : ℝ → ℝ} {Z : H Ω}
  {P : Type} {V : P → ℝ → ℝ × ℝ} {L : Finset P}
  {l r t : ℝ} {B : Band p t} {i : Fibre p t}

/-- Each prescribed function on the first branch is copied with the
orientation ratio on tied branches and with zero elsewhere. -/
def Copied (B : Band p t) (i : Fibre p t) (φ Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ)
    (L : Finset P) (l r : ℝ) (ψ g : ℝ → ℝ) : Prop :=
  (∀ u ∈ Ioo l r, ∀ j,
    (B.SignedTied i j φ Y V L u →
      g (B.a j u) = Real.sign (deriv p.u (B.a j u) / deriv p.u (B.a i u)) * ψ (B.a i u)) ∧
    (¬ B.SignedTied i j φ Y V L u → g (B.a j u) = 0)) ∧
  ∀ y, p.u y ∉ Ioo l r → g y = 0

/-- The remaining packet conclusion, restricted to the selected subbands
needed by the reflection argument. -/
def JointPackets (dom : Domain Ω Γ) (p : Densities c) (Z : H Ω)
    (φ Y : ℝ → ℝ) {P : Type} (V : P → ℝ → ℝ × ℝ) : Prop :=
  ∀ {t : ℝ} {B : Band p t} {i L l r}, B.Selected i φ Y V L l r →
    ∀ u ∈ Ioo l r, ∃ a b : ℝ, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
    ∀ n : ℕ, ∀ ψ g : Fin n → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
        tsupport (ψ k) ⊆ B.a i '' Ioo a b) →
      (∀ k, Copied B i φ Y V L a b (ψ k) (g k)) →
      AvailableList dom c Z φ g

theorem copied_singleton (hs : Ioo l r ⊆ Ioo B.low B.high)
    (ha : B.Alone i φ Y V L l r) {a b : ℝ} (hi : Ioo a b ⊆ Ioo l r)
    {ψ : ℝ → ℝ} (hp : tsupport ψ ⊆ B.a i '' Ioo a b) :
    Copied B i φ Y V L a b ψ ψ := by
  constructor
  · intro u hu j
    have h := hs (hi hu)
    constructor
    · intro ht
      obtain rfl := ha j u (hi hu) ht
      rw [div_self (B.slope_ne i h),Real.sign_one,one_mul]
    · intro ht
      apply image_eq_zero_of_notMem_tsupport
      intro hn
      obtain ⟨w,hw,he⟩ := hp hn
      have hw' := congrArg p.u he
      rw [B.right w (hs (hi hw)) i,B.right u h j] at hw'
      subst w
      obtain rfl := B.distinct u h he
      exact ht ⟨rfl,rfl,fun _ _ => rfl⟩
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hn
    obtain ⟨u,hu,rfl⟩ := hp hn
    exact hy ((B.right u (hs (hi hu)) i).symm ▸ hu)

theorem JointPackets.singleton (h : JointPackets dom p Z φ Y V)
    (hz : ProfileLift p Z) (hs : B.Selected i φ Y V L l r) (ha : B.Alone i φ Y V L l r) :
    LocalSaturation dom p φ := by
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hs.nonempty
  obtain ⟨a,b,h₀,hi,hg⟩ := h hs u hu
  obtain ⟨d,e,hde,hsub⟩ := B.contains_interval i (h₀.1.trans h₀.2) (hi.trans hs.inside)
  obtain ⟨x,hdx,hxe⟩ := exists_between hde
  obtain ⟨y,hxy,hye⟩ := exists_between hxe
  have hin (w : ℝ) (hw : w ∈ Ioo d e) : w ∈ Ioo 0 c.L ∧ deriv p.u w ≠ 0 := by
    obtain ⟨s,h',rfl⟩ := hsub hw
    have hh := hs.inside (hi h')
    exact ⟨positive_preimage p (B.positive.trans hh.1) (B.right s hh i),B.slope_ne i hh⟩
  have hk : Ioo x y ⊆ Ioo d e := Ioo_subset_Ioo hdx.le hye.le
  refine ⟨Z,hz,x,y,(hin x ⟨hdx,hxe⟩).1.1,hxy,(hin y ⟨hdx.trans hxy,hye⟩).1.2,
    fun w hw => (hin w (hk hw)).2,?_⟩
  intro n ψ hψ
  have hm k := (hψ k).2.2.trans (hk.trans hsub)
  exact hg n ψ ψ (fun k => ⟨(hψ k).1,(hψ k).2.1,hm k⟩)
    (fun k => copied_singleton hs.inside ha hi (hm k))

theorem JointPackets.height (h : JointPackets dom p Z φ Y V)
    (hz : ProfileLift p Z) (hφ : Trace c φ) (ht : HeightTest p φ)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L)) :
    LocalSaturation dom p φ ∧ Steering p φ := by
  obtain ⟨_,_,_,_,_,_,hs,ha⟩ := ht.select hφ hY hV
  have hl := h.singleton hz hs ha
  exact ⟨hl,hl.steering hφ ht.overlap⟩

theorem JointPackets.tied (h : JointPackets dom p Z φ Y V)
    (hz : ProfileLift p Z) (hφ : Trace c φ) (ho : Overlap p φ)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L))
    (hn : ¬ LocalSaturation dom p φ) :
    ∃ t : ℝ, ∃ B : Band p t, ∃ i j L l r, B.Selected i φ Y V L l r ∧ i ≠ j ∧
      (∀ u ∈ Ioo l r, ∀ M : Finset P, B.SignedTied i j φ Y V M u) ∧
      ∃ e d : ℝ, B.SignedCopies i j φ Y V l r e d := by
  obtain ⟨_,B,i,L,l,r,hs⟩ := select_signed hφ ho hY hV
  obtain ⟨j,hj,hc⟩ := hs.or_copies.resolve_left (hn ∘ h.singleton hz hs)
  exact ⟨_,B,i,j,L,l,r,hs,hj,hc⟩

end SingleControl.Reflection
