module
public import SingleControl.UniformReturnCompact

/-! Splitting off an arbitrarily short free tail with compact incoming data. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

variable {f g : Family Ω l L R T} {s : ℝ}

theorem split {u : ℝ → ι → ℝ → ℝ} (dom : Domain Ω Γ) (hl : 0 < l)
    (hab : Window T a b) (hs : s ∈ Ioo a b)
    (hu : Commands a s u) (hf : Acts w a b u f) (hg : Acts w a s u g)
    (α : ℝ) (q : Parameters Ω l L R T) (x : Solenoidal Ω) :
    f α q x = idle dom hl s b q (g α q x) := by
  have hν := hl.trans_le q.band.1
  have has : Window T a s := ⟨hab.1,hs.1,hs.2.le.trans hab.2.2⟩
  have hsb : Window T s b := ⟨hab.1.trans hs.1.le,hs.2,hab.2.2⟩
  have hi : End q.ν s b (Multiple.drive q.F w (u α)) (g α q x)
      (idle dom hl s b q (g α q x)) := by
    apply (idle_end dom hl hsb q (g α q x)).congr
    intro t ht
    symm
    apply Multiple.drive_eq
    intro i
    simpa only [Pi.zero_apply,Pi.add_apply,add_zero] using hu.right (v := 0) α i ht.1
  have hmem := drive_mem q w hu α
  exact (hf α q x).unique ((hg α q x).merge hi dom hν has hsb hmem) dom hν hab hmem

theorem earlier (dom : Domain Ω Γ) (hl : 0 < l) (hab : Window T a b)
    (hf : f ∈ reach w l L R T a b) (B : Set (Solenoidal Ω)) (hB : IsCompact B)
    (M : ℝ) (_hM : 0 < M) :
    ∃ D : Set (Solenoidal Ω), IsCompact D ∧ ∀ δ : ℝ, 0 < δ →
      ∃ s ∈ Ioo a b, b-s < δ ∧ ∃ g ∈ reach w l L R T a s,
        ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T, ∀ x ∈ B,
          g α q x ∈ D ∧ f α q x = idle dom hl s b q (g α q x) := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨N,hN⟩ := hB.exists_bound_of_continuousOn (continuousOn_id' (s := B))
  obtain ⟨C,hC⟩ := load_bound (l := l) (L := L) w hu M R T
    (hab.1.trans (hab.2.1.le.trans hab.2.2))
  obtain ⟨p,t,hp,hpt,ht,h⟩ := hu
  let d := (b-a)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hab.2.1)
  obtain ⟨D,hD,hc⟩ := JointWall.bounded_recover dom (delayed dom l d N C)
  refine ⟨D,hD,fun δ hδ => ?_⟩
  have hlb : max t (max (a+d) (b-δ)) < b := by
    rw [max_lt_iff,max_lt_iff]
    exact ⟨ht, by unfold d; linarith [hab.2.1], sub_lt_self _ hδ⟩
  obtain ⟨s,h₁,h₂⟩ := exists_between hlb
  rw [max_lt_iff,max_lt_iff] at h₁
  have hs : s ∈ Ioo a b := ⟨(lt_add_of_pos_right a hd).trans h₁.2.1,h₂⟩
  have has : Window T a s := ⟨hab.1,hs.1,h₂.le.trans hab.2.2⟩
  have hu : Commands a s u := ⟨p,t,hp,hpt,h₁.1,h⟩
  obtain ⟨g,hg⟩ := acts (L := L) (R := R) dom hl w has hu
  refine ⟨s,hs,by linarith [h₁.2.2],g,⟨u,hu,hg⟩,fun α hα q x hx =>
    ⟨?_,split dom hl hab hs hu hf hg α q x⟩⟩
  obtain ⟨z,hz,he⟩ := delayed_end dom hl q.band.1 hd (by linarith [h₁.2.1]) has
    (drive_mem q w hu α) (hC α hα q) (hN x hx) (hg α q x)
  rw [← he]
  exact hc z hz

end Bounded
end SingleControl.UniformReturn
