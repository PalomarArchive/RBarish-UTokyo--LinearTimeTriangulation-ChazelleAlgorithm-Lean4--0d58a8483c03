module

public import Chazelle.Core.FactsInterior

/-!
# WP-B: the cut structure of the good models

`cutStructureNC : CutStructureSpecNC` — the combinatorial Lemmas 2.1–2.2 for every good model
(chain models of chains of simple polygons, interior models of simple polygons) and every finite
admissible family: a non-cut position inside a walk edge faces exactly one region, every region is
faced, and two **non-cut** positions face the same region iff no chord separates their keys.

`CutStructureSpec` (after review finding B1) is this statement; `cutStructure` is in
`Chazelle.Core.FactsAttach`.  Parts 1 and 2 alone are `cutStructure_parts12`.
-/

namespace Chazelle.Core

@[expose] public section

/-- **WP-B: the cut structure** (corrected statement, non-cut positions in part 3). -/
theorem cutStructureNC : CutStructureSpecNC := by
  intro M Q F hM hF
  have hW := walkAx_of_goodModel hM
  obtain ⟨hfin, hAdm, -⟩ := hF
  refine ⟨fun p t hp ht0 ht1 hcut => hW.faces_existsUnique hAdm hfin hp ⟨ht0, ht1⟩ hcut,
    fun U hU => hW.exists_faces hAdm hfin hU, ?_⟩
  intro p p' t t' U U' hU hU' hp hp' ht0 ht1 ht0' ht1' hcut hcut' hf hf'
  exact hW.eq_iff_not_separates hAdm hfin hU hU' hp hp' ⟨ht0, ht1⟩ ⟨ht0', ht1'⟩ hcut hcut' hf hf'

/-- Parts 1 and 2 of `CutStructureSpec`, as stated there. -/
theorem cutStructure_parts12 :
    ∀ (M : Model) (Q : Polygon) (F : Set (Set Point)), GoodModel M → M.ChordFamily Q F →
      (∀ (p : ℕ) (t : ℝ), p < M.W.n → 0 < t → t < 1 → ¬ M.IsCut F (p + t) →
        ∃! U, U ∈ M.regions F ∧ M.Faces p t U) ∧
      (∀ U ∈ M.regions F, ∃ (p : ℕ) (t : ℝ), p < M.W.n ∧ 0 < t ∧ t < 1 ∧ M.Faces p t U) :=
  fun M Q F hM hF => ⟨(cutStructureNC M Q F hM hF).1, (cutStructureNC M Q F hM hF).2.1⟩

end

end Chazelle.Core
