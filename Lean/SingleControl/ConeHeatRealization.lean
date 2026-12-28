module
public import SingleControl.ConeHeatReadLimit

/-! # From cone-valued extra traces to ordinary scalar control families -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
set_option maxHeartbeats 1750000
variable {Γ A E : Set Plane} {L δ : ℝ} {f : Frame L}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}

theorem Setup.finite (a : Setup f c p φ) (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0) :
    FiniteRealization h p a.Y₀ φ := by
  intro T η ε x y b hx hy hb ht hη hε U V₀ _ _ _ _ _ _ X₀ F I α hA h₀ G D hG m P e he hj hg
  let κ : U × V₀ → V₀ := Prod.snd
  let X₁ := X₀.comp (ContinuousMap.fst : C(U × V₀,U))
  let F₁ := F.comp (ContinuousMap.fst : C(U × V₀,U))
  let G₀ := G.comp (ContinuousMap.snd : C(U × V₀,V₀))
  let G₁ := D.comp (ContinuousMap.snd : C(U × V₀,V₀))
  let A₁ := fun z : U × V₀ => α z.2
  have hA' : Background T T I A₁ :=
    ⟨fun z => hA.valid z.2,hA.compact,hA.inner,fun z => hA.common z.2,
      fun j => (hA.joint j).comp (continuous_fst.snd.prodMk continuous_snd)⟩
  have hc : Continuous (fun z : (U × V₀) × ℝ => A₁ z.1 z.2) := by simpa using hA'.joint 0
  have hp : 0 < b := hx.trans (hy.trans hb)
  have hi (z : U × V₀) : JointWall.Idle b (A₁ z) ((G₀+G₁) z) :=
    idle_program (hG z.2) (h₀ z.2) hp.le hb (hg z.2)
  obtain ⟨q,hq⟩ := JointWall.response h a.lift (A := A₁) hc (starts X₁) F₁
    (G₀+G₁) hp.le ht hi
  have hu := a.read_limit (D := P) (κ := κ) (X₀ := X₁) (F₁ := F₁) (G₀ := G₀) (G₁ := G₁)
    (q := q) tube h hφ hne hA' continuous_snd hj (fun z => hG z.2)
    (fun z t hm => h₀ z.2 t hm.1) he (fun z => hg z.2) hq hx.le hp hb ht hε

  have hw : 0 < y-x := sub_pos.mpr hy
  have hv : Tendsto (fun n : ℕ => (y-x)/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hw (Nat.cast_pos.mpr hn)
  have hs := signals P hA hw hx.le (by simpa using hx)
    (by rw [add_sub_cancel]; exact hb.trans ht) hη
  obtain ⟨n,hr,⟨hh,hvalid,hend,hpr⟩,hn⟩ :=
    ((hv.eventually hu).and (hs.and (eventually_gt_atTop 0))).exists
  have ht' : x + n*((y-x)/n) = y := by
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',add_sub_cancel]
  refine ⟨_,⟨_,hvalid⟩,hend,hpr,?_⟩
  intro u v g hg' z w hz hw'
  have hw'' : w = q (u,v) :=
    hw'.unique (hq (u,v)) a.lift (hA.valid v).smooth.continuous (hp.trans ht).le
  exact hw''.symm ▸ hr hh n ht' (u,v) g z hg' hz

/-- Every compact family with an extra cone-valued inlet trace admits a
single-amplitude realization, with one common accuracy for all data.
The terminal primitive is preserved exactly. -/
theorem realization {Ω : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {Y : H Ω}
    (h : Domain Ω Γ) (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (hne : ∃ y, φ y ≠ 0) : JointWall.ConeRealization h p Y φ := by
  obtain ⟨L,f,A,E,δ,he,_,tube⟩ := Rough.tube_exists h
  subst Ω
  obtain ⟨a⟩ := setup tube h p hφ
  have hy := hY.unique a.lift h
  subst Y
  intro T η ε
  exact FiniteRealization.realization (a.finite tube h hφ hne) a.lift

end SingleControl.Cone.Passive
