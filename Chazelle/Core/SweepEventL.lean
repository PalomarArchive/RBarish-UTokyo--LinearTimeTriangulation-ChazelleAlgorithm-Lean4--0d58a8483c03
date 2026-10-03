module

public import Chazelle.Core.SweepQueryL
public import Chazelle.Core.SweepEvent

/-!
# The sweep (WP-D), mirror part 7: brackets (left side)

Mirror (sweep with `i = 1`, generated from `SweepEvent.lean` by exchanging the roles of `C₁` and `C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sidePrev sideNext sideLeft freeIn regionsIn
  sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace Sweep

section Bracket

variable (J : Merge.Junction)

/-- **Brackets have no label.**  Let a chord `e` of `F₂⁺` be attached at two positions of the
`C₂` part (offsets from the base of the right stretch at least the length of the stretch), and let
a non-cut position inside a walk edge, strictly between them in offsets, face the region `G`.
Then `G` has no label. -/
theorem no_label_of_bracketL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {pa pb : ℕ} {ta tb : ℝ}
    (hA : SideAttach (chainModel J.whole).W e pa ta) (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hAB : sidePt (chainModel J.whole).W pa ta ≠ sidePt (chainModel J.whole).W pb tb)
    (hAo : ((lL1 J + lL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pa + ta))
    (hBo : ((lL1 J + lL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb))
    {px : ℕ} {tx : ℝ} (hpx : px < (chainModel J.whole).W.n) (htx : tx ∈ Ioo (0 : ℝ) 1)
    (hcx : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (px + tx))
    (hfx : (chainModel J.whole).Faces px tx G)
    (hbtw : Btw (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pa + ta))
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb))
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (px + tx))) :
    ∀ V, ¬ LLabel J S₁ G V := by
  rintro V ⟨d, hd, t, ht, hc, hf, -⟩
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hn := hC.n_pos
  set n := (chainModel J.whole).W.n with hndef
  set g := 6 + tpos J.whole (J.m₁ + 2 * J.m₂) with hgdef
  have hg : g < n := hC.hg
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
  have hgn : (g : ℝ) < n := by exact_mod_cast hg
  have hne := (hC.hM.eq_iff_not_separates hC.hF hC.hfin hG hG hpx (Nat.mod_lt _ hn) htx ht hcx
    hc hfx hf).1 rfl e he
  apply hne
  refine ⟨pa, pb, ta, tb, hA, hB, hAB, ?_⟩
  have hk13 := WalkAx.key_ne_of_pt_ne (M := chainModel J.whole) hA hB hAB
  obtain ⟨a0, a1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  obtain ⟨x0, x1⟩ := Corr.key_mem hpx htx.1.le htx.2
  obtain ⟨y0, y1⟩ := Corr.key_mem (Nat.mod_lt (g + d) hn) ht.1.le ht.2
  have hoy : off n g (((g + d) % n : ℕ) + t) = d + t := off_key hg (by have := hC.hL; omega)
    ht.1.le ht.2
  have hyrl : (d : ℝ) + t < ((lL1 J + lL2 J : ℕ) : ℝ) := by
    have : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith [ht.2]
  have hxy : (px : ℝ) + tx ≠ (((g + d) % n : ℕ) : ℝ) + t := by
    intro h
    have := congrArg (off n g) h
    rw [hoy] at this
    unfold Btw at hbtw
    rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hxa : (px : ℝ) + tx ≠ pa + ta := fun h => hcx ⟨e, he, pa, ta, hA, h⟩
  have hxb : (px : ℝ) + tx ≠ pb + tb := fun h => hcx ⟨e, he, pb, tb, hB, h⟩
  have hya : (((g + d) % n : ℕ) : ℝ) + t ≠ pa + ta := fun h => hc ⟨e, he, pa, ta, hA, h⟩
  have hyb : (((g + d) % n : ℕ) : ℝ) + t ≠ pb + tb := fun h => hc ⟨e, he, pb, tb, hB, h⟩
  refine (sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 hk13 hxy hxa hxb hya hyb).2 ?_
  rw [hoy]
  unfold Btw at hbtw ⊢
  constructor
  · intro h1 h2
    rcases h1 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hbtw with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  · intro h1
    rcases hbtw with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · right; constructor <;> linarith
    · exfalso; apply h1; right; constructor <;> linarith

end Bracket

end Sweep

end

end Chazelle.Core
