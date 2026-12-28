module
public import SingleControl.SignedRealizationAttempts

/-! # Compactness and the two limits of signed packet delivery -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace

open Planar.ArcControl

open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable [Live I B₀ j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}

variable {a₀ b₁ : ℝ}

variable {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  {S K₁ s μ γ κ C₀ C₁ C₂ R₁ R₂ η₀ ε : ℝ}
  {l₀ : VelocityInterpolation (interior A) K₁}
  {X : C(K₃,Solenoidal (interior A))} {F₀ : C(K₃,Reset.Drive (interior A) S)}
  {α₀ α₁ β₀ : P → ℝ → ℝ}
  {G₀ : C(P,Signals c S)} {Z : C(K₃ × P,Scalar (interior A))}
  {U₀ R₀ : P → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior A) →L[ℝ] H (interior A)}
  {D₀ : P → Cone.Rough.V (interior A) S →L[ℝ] Load (interior A) S}
  {C : ℝ} {err : ℝ → ℝ}

theorem round_exists
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : SingleControl.Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hT : 0 < T) (ha : 0 < a₀) (h₀ : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hU : Varies α₀ U₀) (hD : ∀ k, Channel v₀.Y₀ (α₁ k) (U₀ k) (D₀ k) C)
    (hα : ∀ k t, s ≤ t → α₁ k t = 0)
    (hβ : ∀ k, Continuous (β₀ k))
    (hR : ∀ k, ⇑(R₀ k) =ᵐ[time S] (Ioc a₀ b₁).indicator (β₀ k))
    (hM : ∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (drift dom m α b₀ T gain x))
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h))
    (hl : 0 ≤ R₁) (hr : 0 ≤ R₂) (he : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ →
      ∀ g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h,
      ∃ σ : Fin n → Slot, Clock.Timing S a₀ b₁ h ((T^6*gain)*h) σ ∧
        Nonempty (Attempt dom l₀ s γ κ C₀ C₁ C₂ R₁ R₂ h μ σ X F₀ v₀.q v₀.Y₀ I.φ α₀ β₀ U₀
          g.Q g.packet η₀ ε (err h))) :
    Nonempty (Round tube dom l₀ a₀ b₁ s μ X F₀ v₀.q y v₀.Y₀ I.φ α₀ β₀ U₀ R₀ G₀ Z D₀ M₀ v₀.M η₀ ε
      (correctionConstant gain M B J lo hi * T * √L)) := by
  obtain ⟨k,r,d,z,ht,hk,hz,hn⟩ := plan.sequence hψ hy hT h₀ hd _ hp
  choose σ hh using fun n => (hk n).2.2
  let tr := fun n => (hh n).2.some
  obtain ⟨D',hD'⟩ := Calibration.window_exists S a₀ b₁ μ M₀ v₀.M
  have hs₀ : 0 < s := ha.trans (h₀.trans hb)

  let sol (u : K₃ × P) := (answer_exists tube dom l₀ (X u.1) (F₀ u.1) v₀.q y z
    hb hs₀ hs (hD u.2) hD' (hα u.2) (hR u.2)).some
  refine ⟨⟨z,hz,D',hD',sol,fun n => (tr n).Z,fun n => (tr n).trial,?_⟩⟩
  intro i hi τ' v hv
  have hh₁ := ht.comp hi
  have hu := Calibration.approach (fun n => (tr (i n)).close (τ' n)) (he.comp hh₁)
    (hU (fun n => (τ' n).2) v.2 hv.drift)
  exact plan.answer_mesh (fun n => d (i n)) (sol v)
    (fun n => (tr (i n)).reading (τ' n)) hs₀ hs ha.le (hb.trans hs).le (hD v.2)
    (hR v.2) hM hD' (tendsto_nhdsWithin_iff.mp hh₁).1
    (fun n => by rw [(hk (i n)).1,add_sub_cancel]) (fun n => (hh (i n)).1.cell) hl hr
    (hn.subseq hi) (hβ v.2) hv.scalar hv.start hv.drive hu

end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace

open Planar.ArcControl

open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable [Live I B₀ j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}

variable {a₀ b₁ : ℝ}

variable {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  {S K₁ s μ γ κ C₀ C₁ C₂ R₁ R₂ η₀ ε : ℝ}
  {l₀ : VelocityInterpolation (interior A) K₁}
  {X : C(K₃,Solenoidal (interior A))} {F₀ : C(K₃,Reset.Drive (interior A) S)}
  {α₀ α₁ β₀ : P → ℝ → ℝ}
  {G₀ : C(P,Signals c S)} {Z : C(K₃ × P,Scalar (interior A))}
  {U₀ R₀ : P → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior A) →L[ℝ] H (interior A)}
  {D₀ : P → Cone.Rough.V (interior A) S →L[ℝ] Load (interior A) S}
  {C : ℝ} {err : ℝ → ℝ}

variable [CompactSpace K₃] [T2Space K₃] [CompactSpace P] [T2Space P]
  {I₀ J₀ : Set ℝ} {r : Lp ℝ 2 (time S)}

theorem Clocked.round (clocked : Clocked)
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : SingleControl.Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hS : 0 < S) (hη : 0 < η₀) (hε : 0 < ε)
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S))
    (hA : Cone.Background S S I₀ α₀) (hD : Cone.Background S S J₀ β₀)
    (hc : Continuous (fun x : P × ℝ => β₀ x.1 x.2)) (ho : 1 ≤ O)
    (hO : ∀ y, ∀ t ∈ Icc 0 S, |β₀ y t| ≤ O)
    (ha : 0 < a₀) (h₀ : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hsup : I₀ ∪ J₀ ⊆ Ioo a₀ b₁)
    (hU : ∀ k, ⇑(U₀ k) =ᵐ[time S] α₀ k)
    (hR : ∀ k, ⇑(R₀ k) =ᵐ[time S] β₀ k) (hr : ⇑r =ᵐ[time S] Clock.refund a₀)
    (hT : 0 < T) (hd₀ : 0 ≤ D)
    (hc₀ : 2 * angleCost a₀ b₁ α gain b T < η₀/2)
    (hB : ∀ k, Channel v₀.Y₀ (α₀ k + angleCost a₀ b₁ α gain b T • Clock.refund a₀)
      (U₀ k + angleCost a₀ b₁ α gain b T • r) (D₀ k) C)
    (hM : ∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (drift dom m α b₀ T gain x))
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h)) :
    Nonempty (Round tube dom l₀ a₀ b₁ s (meanShift gain b T) X F₀ v₀.q y v₀.Y₀ I.φ α₀ β₀
      (fun k => U₀ k + angleCost a₀ b₁ α gain b T • r) R₀ G₀ Z D₀ M₀ v₀.M η₀ ε
      (correctionConstant gain M B J lo hi * T * √L)) := by
  let d := angleCost a₀ b₁ α gain b T
  have hr' := fun k => shift_ae (hU k) hr d
  have hsup' := union_subset_iff.mp hsup
  have hs₀ : ∀ k, tsupport (α₀ k) ⊆ Ioo a₀ b₁ := fun k => (hA.common k).trans hsup'.1
  have hs₁ : ∀ k, tsupport (β₀ k) ⊆ Ioo a₀ b₁ := fun k => (hD.common k).trans hsup'.2
  have hv : Varies α₀ U₀ := fun u v hu => full_limit (hU v) (fun n => hU (u n)) hu
  obtain ⟨κ,C₀,C₁,C₂,R₁,R₂,err,hl,hr₂,he,hp⟩ := clocked (W := W) (G := G)
    plan l₀ hS hη hε X F₀ α₀ β₀ hA hD hc ho hO ha h₀ hb hs hsup hT hd₀ hc₀
    (fun k => U₀ k + d • r) hr'
  exact round_exists plan hψ hy hT ha h₀ hb hs (shifted_varies hv r d) hB
    (fun k => shift_off ha h₀ hb (hs₀ k) d) (fun k => (hD.valid k).smooth.continuous)
    (fun k => amplitude_window (hR k) (hs₁ k)) hM hd hl hr₂ he hp

end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace

open Planar.ArcControl

open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word

theorem Clocked.compact (h : Clocked) : CompactGrid := by
  intro A E Γ dom c p I L δ R t u τ f B₀ U F q e j _ ψ tube v₀ a band z hψ hz
    b prep m K α b₀ M N gain lo hi B J O plan S η ε H l hS hη hε
    K₀ P _ _ _ _ _ _ X drive A₀ D G Z I₀ J₀ a₀ a₁ s hA hD hc ho hO ha hab hb hs hsup hg hread
  obtain ⟨H₀,hH,hY⟩ := profile_bound v₀.lift dom
  obtain ⟨r,hr⟩ := amplitude_exists S (Clock.refund_smooth a₀).continuous
  choose U₀ hU using fun k => amplitude_exists S (hA.valid k).smooth.continuous
  choose R₀ hR using fun k => amplitude_exists S (hD.valid k).smooth.continuous
  obtain ⟨C,hbase,hcorr⟩ := channels_refund hA hU hr dom hH hY
  obtain ⟨base,hbase⟩ := hbase
  obtain ⟨θ,hθ,hcase⟩ := angle_sequence hη a₀ a₁ α gain b plan.cells
  let d := angleCost a₀ a₁ α gain b ∘ θ
  let μ := meanShift gain b ∘ θ
  let hD' := fun n => hcorr (d n) (hcase n).2.1
  let D' := fun n => (hD' n).choose
  obtain ⟨W₀,_,hM⟩ := drift_multiplier dom m α b₀ gain
  let ht := fun n => hM (θ n) (hcase n).1.le
  let M' := fun n => (ht n).choose
  have runs (n : ℕ) : Nonempty (Round tube dom l a₀ a₁ s (μ n) X drive v₀.q z v₀.Y₀ I.φ A₀ D
      (fun k => U₀ k + d n • r) R₀ G Z (D' n) (M' n) v₀.M η ε
      (correctionConstant gain M B J lo hi * θ n * √L)) := by
    obtain ⟨W,G₁,D₁,hD₁,ht'⟩ := (hcase n).2.2.2
    exact h.round plan hψ hz hS hη hε X drive hA hD hc ho hO ha hab hb hs hsup hU hR hr
      (hcase n).1 hD₁ (hcase n).2.2.1 (hD' n).choose_spec (ht n).choose_spec.2 ht'
  have hu := union_subset_iff.mp hsup
  have h₁ (k) := (hA.common k).trans hu.1
  have h₂ (k) := (hD.common k).trans hu.2
  have h₃ := fun k => paired_signal (hg k) v₀.trace hz (hU k) (hR k)
  have hs₀ := ha.trans (hab.trans hb)
  have hd : Tendsto d atTop (𝓝 0) := (Signed.grid_cost a₀ a₁ α gain b).comp hθ
  have hμ : Tendsto μ atTop (𝓝 0) := (mean_zero gain b).comp hθ
  exact two_limits hY hs₀ hs hbase hR h₂ h₃
    (fun k => paired_idle hs₀.le hb.le (h₁ k) (h₂ k) (hU k) (hR k) (h₃ k))
    (fun k v => (hread k v _).mpr rfl) (tendsto_nhdsWithin_iff.mp hθ).1 hd hμ
    (fun n => (ht n).choose_spec.1) (fun n => (hD' n).choose_spec)
    (fun n => (runs n).some)


end

end SingleControl.SignedRealization
