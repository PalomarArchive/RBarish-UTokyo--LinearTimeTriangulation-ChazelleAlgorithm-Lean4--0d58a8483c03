module

public import Chazelle.Core.SweepTop
public import Chazelle.Core.SweepChainT2

/-!
# The sweep (WP-D), part 11: the event-loop invariant (stack rule for wall pieces)

* `side_region_exists`, `after_side`, `before_side`, `after_side_tie`: the region faced just after
  (before) a cut key lies on a side of a chord attached there (event-loop item (c)).
* `transparent_closed`, `composite_transparent`: a closed block of keys is transparent; in
  particular two wall pieces of one wall-to-wall chord of `S₂` meeting at a vertex of `C₁` form a
  transparent bracket (the stack rule, design §10.t).
* `Valid`: the invariant of the sweep's label `λ` for the current region `G` of `F₂⁺`: every
  label of `G` is `λ`, and if `G` has no label, `λ` is a virtual label of `G` or `G` is the middle
  region of a tie leaving the stretch.
* `valid_of_vlabel`, `valid_of_rlabel`, `valid_of_tieOut`: the rules of the event loop establish
  `Valid`; `detect_valid`: from a valid state, the next stretch-anchored cut is found.
* `F₂plus_cases`, `shared_tie_partner`: event-loop item (b).

## RAM obligations (accepted design, §10.t and round 8)

* **Wall pieces (stack rule).**  Both attachments of every piece seen from a box-wall endpoint of
  a chord of `S₂` are precomputed stops.  At the first one the label is pushed, at the second one
  it is popped (`bracket_transparent`, `composite_transparent`), except when the attachment on
  `C₁` is a tie with a stretch-anchored piece of the same chord, where the fused rule of that
  piece applies.  The precomputation shoots from the wall point `b` in the model of `C₁` at the
  arcs of the region of `S₁` of `b`, **splitting the subarc at the key of `b`** so that the origin
  is not on the target subarc (`ShooterOK`, finding E2).
* **Queries at the shared vertex** are answered by the shared chord in the query's direction
  (when free); no shot is made in the model of `C₂` (E2).
* **Detection shots** are made from endpoints of exit chords of the label that are neither the
  shared vertex (shared chords are always candidates) nor on the box (wall pieces are stops) nor
  on the slit of `C₁` (such a chord is at or above the top of `C₁` and meets `C₁` at most at its
  top vertex, a vertex case; otherwise the shot is skipped).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideKey_inj)
open WalkEmbed

namespace Sweep

/-! ## The region after a cut key (item (c)) -/

/-- Every chord of a finite admissible family has a region on each side. -/
theorem side_region_exists {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {c : Set Point} (hc : c ∈ F) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) :
    ∃ U ∈ M.regions F, SideOf M ρ c U := by
  obtain ⟨Up, Dn, hUp, hDn, -, hside, -⟩ := chordSides_of_system (hM.sys F hF hfin) hc
  rcases hρ with rfl | rfl
  · exact ⟨Up, hUp, fun z hz hzD => (hside z hz hzD).mono fun δ h => by simpa using h.1⟩
  · exact ⟨Dn, hDn, fun z hz hzD => (hside z hz hzD).mono fun δ h => by
      simpa [sub_eq_add_neg] using h.2⟩

/-- Two regions faced just after the same position are equal. -/
theorem after_unique {M : Model} {F : Set (Set Point)} {p : ℕ} {t : ℝ} (ht1 : t < 1)
    {U U' : Set Point} (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (h : AfterFaces M p t U) (h' : AfterFaces M p t U') : U = U' := by
  obtain ⟨δ, hδ, h1⟩ := h
  obtain ⟨δ', hδ', h2⟩ := h'
  set s := min (min δ δ') (1 - t) / 2 with hs
  have hs0 : 0 < s := by
    have : 0 < min (min δ δ') (1 - t) := lt_min (lt_min hδ hδ') (by linarith)
    linarith
  have hs1 : s < δ := by
    have := min_le_left (min δ δ') (1 - t); have := min_le_left δ δ'; linarith
  have hs2 : s < δ' := by
    have := min_le_left (min δ δ') (1 - t); have := min_le_right δ δ'; linarith
  have hs3 : t + s < 1 := by have := min_le_right (min δ δ') (1 - t); linarith
  exact WalkAx.faces_unique hU hU' (h1 s hs0 hs1 hs3) (h2 s hs0 hs2 hs3)

/-- Two regions faced just before the same position are equal. -/
theorem before_unique {M : Model} {F : Set (Set Point)} {p : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    {U U' : Set Point} (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (h : BeforeFaces M p t U) (h' : BeforeFaces M p t U') : U = U' := by
  obtain ⟨δ, hδ, h1a, h1b⟩ := h
  obtain ⟨δ', hδ', h2a, h2b⟩ := h'
  rcases ht0.lt_or_eq with htp | ht00
  · set s := min (min δ δ') t / 2 with hs
    have hs0 : 0 < s := by
      have : 0 < min (min δ δ') t := lt_min (lt_min hδ hδ') htp
      linarith
    have hs1 : s < δ := by
      have := min_le_left (min δ δ') t; have := min_le_left δ δ'; linarith
    have hs2 : s < δ' := by
      have := min_le_left (min δ δ') t; have := min_le_right δ δ'; linarith
    have hs3 : s < t := by have := min_le_right (min δ δ') t; linarith
    exact WalkAx.faces_unique hU hU' (h1a htp s hs0 hs1 hs3) (h2a htp s hs0 hs2 hs3)
  · subst ht00
    set s := min δ δ' / 2 with hs
    have hs0 : 0 < s := by have : 0 < min δ δ' := lt_min hδ hδ'; linarith
    have hs1 : s < δ := by have := min_le_left δ δ'; linarith
    have hs2 : s < δ' := by have := min_le_right δ δ'; linarith
    exact WalkAx.faces_unique hU hU' (h1b rfl s hs0 hs1) (h2b rfl s hs0 hs2)

/-- **The region faced just after a uniquely attached chord** lies on its side `-dir` (item
(c)). -/
theorem after_side {M : Model} {Q : Polygon} {F : Set (Set Point)} (hGM : GoodModel M)
    (hFam : M.ChordFamily Q F) {e : Set Point} (he : e ∈ F) {p : ℕ} {t : ℝ}
    (hA : SideAttach M.W e p t) (huniq : ∀ e' ∈ F, SideAttach M.W e' p t → e' = e) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt M.W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt M.W p t).1))
    {G : Set Point} (hG : G ∈ M.regions F) (hW : AfterFaces M p t G) : SideOf M (-dir) e G := by
  have hM := walkAx_of_goodModel hGM
  have hρ : -dir = 1 ∨ -dir = -1 := by
    rcases hdir with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨U, hU, hS⟩ := side_region_exists hM hFam.2.1 hFam.1 he hρ
  have hfac := (faced_or_middle hGM hFam he hA hρ hU hS hdir).1 huniq
  have hd2 : -dir * dir = -1 := by rcases hdir with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  rw [after_unique hA.2.2.1 hG hU hW (hfac.1 hd2)]
  exact hS

/-- **The region faced just before a uniquely attached chord** lies on its side `dir` (item
(c)). -/
theorem before_side {M : Model} {Q : Polygon} {F : Set (Set Point)} (hGM : GoodModel M)
    (hFam : M.ChordFamily Q F) {e : Set Point} (he : e ∈ F) {p : ℕ} {t : ℝ}
    (hA : SideAttach M.W e p t) (huniq : ∀ e' ∈ F, SideAttach M.W e' p t → e' = e) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt M.W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt M.W p t).1))
    {G : Set Point} (hG : G ∈ M.regions F) (hW : BeforeFaces M p t G) : SideOf M dir e G := by
  have hM := walkAx_of_goodModel hGM
  have hρ : dir = 1 ∨ dir = -1 := by
    rcases hdir with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨U, hU, hS⟩ := side_region_exists hM hFam.2.1 hFam.1 he hρ
  have hfac := (faced_or_middle hGM hFam he hA hρ hU hS hdir).1 huniq
  have hd2 : dir * dir = 1 := by rcases hdir with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  rw [before_unique hA.2.1 hG hU hW (hfac.2 hd2)]
  exact hS

/-- **The regions faced around a tie** (item (c)): at a tie whose leaving edge goes down, the
region faced just after is below the east chord and the region faced just before is below the
west chord; when the edge goes up, the region faced just after is above the west chord and the
region faced just before is above the east chord. -/
theorem after_side_tie {M : Model} {Q : Polygon} {F : Set (Set Point)} (hGM : GoodModel M)
    (hFam : M.ChordFamily Q F) {ce cw : Set Point} (hce : ce ∈ F) (hcw : cw ∈ F)
    (hne : cw ≠ ce) {p : ℕ} {t : ℝ} (hAe : SideAttach M.W ce p t)
    (hAw : SideAttach M.W cw p t) (hE : ∀ z ∈ ce, (sidePt M.W p t).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt M.W p t).1) {G : Set Point} (hG : G ∈ M.regions F) :
    ((M.wb p).2 < (M.wa p).2 → AfterFaces M p t G → SideOf M (-1) ce G) ∧
    ((M.wb p).2 < (M.wa p).2 → BeforeFaces M p t G → SideOf M (-1) cw G) ∧
    ((M.wa p).2 < (M.wb p).2 → AfterFaces M p t G → SideOf M 1 cw G) ∧
    ((M.wa p).2 < (M.wb p).2 → BeforeFaces M p t G → SideOf M 1 ce G) := by
  have hM := walkAx_of_goodModel hGM
  have hF : F ⊆ M.Adm := hFam.2.1
  have hfin : F.Finite := hFam.1
  obtain ⟨Ue, hUe, hSe⟩ := side_region_exists hM hF hfin hce (Or.inr rfl : (-1 : ℝ) = 1 ∨ _)
  obtain ⟨Uw, hUw, hSw⟩ := side_region_exists hM hF hfin hcw (Or.inr rfl : (-1 : ℝ) = 1 ∨ _)
  obtain ⟨Ue', hUe', hSe'⟩ := side_region_exists hM hF hfin hce (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
  obtain ⟨Uw', hUw', hSw'⟩ := side_region_exists hM hF hfin hcw (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
  have fe := fun {ρ U} (hρ : ρ = 1 ∨ ρ = -1) (hU : U ∈ M.regions F) (hS : SideOf M ρ ce U) =>
    (faced_or_middle hGM hFam hce hAe hρ hU hS (Or.inl ⟨rfl, hE⟩)).2 cw hcw hne hAw
  have fw := fun {ρ U} (hρ : ρ = 1 ∨ ρ = -1) (hU : U ∈ M.regions F) (hS : SideOf M ρ cw U) =>
    (faced_or_middle hGM hFam hcw hAw hρ hU hS (Or.inr ⟨rfl, hWd⟩)).2 ce hce hne.symm hAe
  refine ⟨fun hdn hW => ?_, fun hdn hW => ?_, fun hup hW => ?_, fun hup hW => ?_⟩
  · obtain ⟨-, -, h, -⟩ := fe (Or.inr rfl) hUe hSe
    have hfac := (h hdn).2 rfl
    rw [after_unique hAe.2.2.1 hG hUe hW (hfac.1 (by norm_num))]; exact hSe
  · obtain ⟨-, -, h, -⟩ := fw (Or.inr rfl) hUw hSw
    have hfac := (h hdn).2 rfl
    rw [before_unique hAw.2.1 hG hUw hW (hfac.2 (by norm_num))]; exact hSw
  · obtain ⟨-, -, -, h⟩ := fw (Or.inl rfl) hUw' hSw'
    have hfac := (h hup).2 rfl
    rw [after_unique hAw.2.2.1 hG hUw' hW (hfac.1 (by norm_num))]; exact hSw'
  · obtain ⟨-, -, -, h⟩ := fe (Or.inl rfl) hUe' hSe'
    have hfac := (h hup).2 rfl
    rw [before_unique hAe.2.1 hG hUe' hW (hfac.2 (by norm_num))]; exact hSe'

/-! ## Transparent blocks (the stack rule) -/

/-- **A closed block of keys is transparent.**  Let `[A, B]` be an interval of offsets (from a
base `g`) closed under the chords of `F`: every chord with an attachment in `[A, B]` has all its
attachments there.  Then two non-cut positions just outside it (no cut between them and the
block) face the same region. -/
theorem transparent_closed {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {g : ℝ} (hg0 : 0 ≤ g) (hgn : g < M.W.n) {A B : ℝ} (hAB : A ≤ B)
    (hclosed : ∀ c ∈ F, ∀ (q q' : ℕ) (s s' : ℝ), SideAttach M.W c q s →
      SideAttach M.W c q' s' → A ≤ off M.W.n g (q + s) → off M.W.n g (q + s) ≤ B →
        A ≤ off M.W.n g (q' + s') ∧ off M.W.n g (q' + s') ≤ B)
    {pM pP : ℕ} {tM tP : ℝ} (hpM : pM < M.W.n) (hpP : pP < M.W.n)
    (htM : tM ∈ Ioo (0 : ℝ) 1) (htP : tP ∈ Ioo (0 : ℝ) 1)
    (hcM : ¬ M.IsCut F (pM + tM)) (hcP : ¬ M.IsCut F (pP + tP))
    (h1 : off M.W.n g (pM + tM) < A) (h3 : B < off M.W.n g (pP + tP))
    (hnoM : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (pM + tM) < off M.W.n g x ∧ off M.W.n g x < A))
    (hnoP : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (B < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (pP + tP)))
    {U U' : Set Point} (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (hf : M.Faces pM tM U) (hf' : M.Faces pP tP U') : U = U' := by
  refine (hM.eq_iff_not_separates hF hfin hU hU' hpM hpP htM htP hcM hcP hf hf').2
    fun c hc ⟨qa, qb, sa, sb, hQA, hQB, hQAB, hsep⟩ => ?_
  obtain ⟨x0, x1⟩ := Corr.key_mem hpM htM.1.le htM.2
  obtain ⟨y0, y1⟩ := Corr.key_mem hpP htP.1.le htP.2
  obtain ⟨a0, a1⟩ := Corr.key_mem hQA.1 hQA.2.1 hQA.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hQB.1 hQB.2.1 hQB.2.2.1
  set o := off M.W.n g with hodef
  have hin : ∀ {q : ℕ} {s : ℝ}, SideAttach M.W c q s → o (pM + tM) < o (q + s) →
      o (q + s) < o (pP + tP) → A ≤ o (q + s) ∧ o (q + s) ≤ B := by
    intro q s hQ hlo hhi
    obtain ⟨k0, k1⟩ := Corr.key_mem hQ.1 hQ.2.1 hQ.2.2.1
    have hcut : M.IsCut F (q + s) := ⟨c, hc, q, s, hQ, rfl⟩
    constructor
    · by_contra hc'
      push Not at hc'
      exact hnoM _ hcut k0 k1 ⟨hlo, hc'⟩
    · by_contra hc'
      push Not at hc'
      exact hnoP _ hcut k0 k1 ⟨hc', hhi⟩
  have hxa : (pM : ℝ) + tM ≠ qa + sa := fun h => hcM ⟨c, hc, qa, sa, hQA, h⟩
  have hxb : (pM : ℝ) + tM ≠ qb + sb := fun h => hcM ⟨c, hc, qb, sb, hQB, h⟩
  have hya : (pP : ℝ) + tP ≠ qa + sa := fun h => hcP ⟨c, hc, qa, sa, hQA, h⟩
  have hyb : (pP : ℝ) + tP ≠ qb + sb := fun h => hcP ⟨c, hc, qb, sb, hQB, h⟩
  have hxy : (pM : ℝ) + tM ≠ pP + tP := by
    intro h; rw [h] at h1; linarith
  have hkab := WalkAx.key_ne_of_pt_ne hQA hQB hQAB
  have hsep' := (sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 hkab hxy hxa hxb hya hyb).1 hsep
  unfold Btw at hsep'
  have hl : o (pM + tM) < o (pP + tP) := by linarith
  by_cases hqa : o (pM + tM) < o (qa + sa) ∧ o (qa + sa) < o (pP + tP)
  · have := hclosed c hc qa qb sa sb hQA hQB (hin hQA hqa.1 hqa.2).1 (hin hQA hqa.1 hqa.2).2
    have hqb : o (pM + tM) < o (qb + sb) ∧ o (qb + sb) < o (pP + tP) :=
      ⟨by linarith [this.1], by linarith [this.2]⟩
    exact (hsep'.1 (Or.inl hqa)) (Or.inl hqb)
  · have hqb : ¬ (o (pM + tM) < o (qb + sb) ∧ o (qb + sb) < o (pP + tP)) := by
      intro hqb
      have := hclosed c hc qb qa sb sa hQB hQA (hin hQB hqb.1 hqb.2).1 (hin hQB hqb.1 hqb.2).2
      exact hqa ⟨by linarith [this.1], by linarith [this.2]⟩
    have hna : ¬ (o (pM + tM) < o (qa + sa) ∧ o (qa + sa) < o (pP + tP) ∨
        o (pP + tP) < o (qa + sa) ∧ o (qa + sa) < o (pM + tM)) := by
      rintro (h | h)
      · exact hqa h
      · linarith [h.1, h.2]
    have hnb : ¬ (o (pM + tM) < o (qb + sb) ∧ o (qb + sb) < o (pP + tP) ∨
        o (pP + tP) < o (qb + sb) ∧ o (qb + sb) < o (pM + tM)) := by
      rintro (h | h)
      · exact hqb h
      · linarith [h.1, h.2]
    exact hna (hsep'.2 hnb)

/-- **Two chords meeting at a tie form a closed block**: let `e₁` be attached at keys `a` and
`y`, `e₂` at `y` and `b` (offsets `o(a) < o(y) < o(b)`), `e₁` the only chord at `a`, `e₂` the
only chord at `b`, and `e₁ ≠ e₂` (a tie at `y`).  Then `[o(a), o(b)]` is closed under `F`. -/
theorem closed_of_pair {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {g : ℝ} (hg0 : 0 ≤ g) (hgn : g < M.W.n) {e₁ e₂ : Set Point}
    (he₁ : e₁ ∈ F) (he₂ : e₂ ∈ F) (hne : e₁ ≠ e₂) {pa py pb : ℕ} {ta ty tb : ℝ}
    (hA : SideAttach M.W e₁ pa ta) (hY₁ : SideAttach M.W e₁ py ty)
    (hY₂ : SideAttach M.W e₂ py ty) (hB : SideAttach M.W e₂ pb tb)
    (hAY : sidePt M.W pa ta ≠ sidePt M.W py ty) (hYB : sidePt M.W py ty ≠ sidePt M.W pb tb)
    (huA : ∀ c ∈ F, SideAttach M.W c pa ta → c = e₁) (huB : ∀ c ∈ F, SideAttach M.W c pb tb → c = e₂)
    (h1 : off M.W.n g (pa + ta) < off M.W.n g (py + ty))
    (h2 : off M.W.n g (py + ty) < off M.W.n g (pb + tb)) :
    ∀ c ∈ F, ∀ (q q' : ℕ) (s s' : ℝ), SideAttach M.W c q s → SideAttach M.W c q' s' →
      off M.W.n g (pa + ta) ≤ off M.W.n g (q + s) → off M.W.n g (q + s) ≤ off M.W.n g (pb + tb) →
        off M.W.n g (pa + ta) ≤ off M.W.n g (q' + s') ∧
          off M.W.n g (q' + s') ≤ off M.W.n g (pb + tb) := by
  intro c hc q q' s s' hQ hQ' hlo hhi
  obtain ⟨k0, k1⟩ := Corr.key_mem hQ.1 hQ.2.1 hQ.2.2.1
  obtain ⟨ka0, ka1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
  obtain ⟨ky0, ky1⟩ := Corr.key_mem hY₁.1 hY₁.2.1 hY₁.2.2.1
  obtain ⟨kb0, kb1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  set o := off M.W.n g with hodef
  -- the keys of `e₁` and `e₂` lie in the block
  have hk1 : ∀ {r : ℕ} {u : ℝ}, SideAttach M.W e₁ r u → o (pa + ta) ≤ o (r + u) ∧
      o (r + u) ≤ o (pb + tb) := by
    intro r u hR
    rcases key_of_two hM (hF he₁) hA hY₁ hAY hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨h1.le, h2.le⟩
  have hk2 : ∀ {r : ℕ} {u : ℝ}, SideAttach M.W e₂ r u → o (pa + ta) ≤ o (r + u) ∧
      o (r + u) ≤ o (pb + tb) := by
    intro r u hR
    rcases key_of_two hM (hF he₂) hY₂ hB hYB hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨by linarith, le_rfl⟩
  have heq : ∀ {r : ℕ} {u : ℝ} {r' : ℕ} {u' : ℝ}, SideAttach M.W c r u →
      (r : ℝ) + u = r' + u' → 0 ≤ u' → u' < 1 → r = r' ∧ u = u' := by
    intro r u r' u' hR h hu0 hu1
    exact sideKey_inj hR.2.1 hR.2.2.1 hu0 hu1 h
  rcases hlo.lt_or_eq with hlo | hlo
  · rcases hhi.lt_or_eq with hhi | hhi
    · rcases lt_trichotomy (o (q + s)) (o (py + ty)) with h | h | h
      · by_cases hce : c = e₁
        · subst hce; exact hk1 hQ'
        · have := no_cross_off hM hF hfin he₁ hc (Ne.symm hce) hA hY₁ hAY hQ hQ' hg0 hgn h1 hlo h
          exact ⟨this.1, by linarith [this.2]⟩
      · have hk := off_inj hg0 hgn k0 k1 ky0 ky1 h
        obtain ⟨rfl, rfl⟩ := heq hQ hk hY₁.2.1 hY₁.2.2.1
        rcases tie_third hM hF he₁ he₂ hc hne hY₁ hY₂ hQ with rfl | rfl
        · exact hk1 hQ'
        · exact hk2 hQ'
      · by_cases hce : c = e₂
        · subst hce; exact hk2 hQ'
        · have := no_cross_off hM hF hfin he₂ hc (Ne.symm hce) hY₂ hB hYB hQ hQ' hg0 hgn h2 h hhi
          exact ⟨by linarith [this.1], this.2⟩
    · have hk := off_inj hg0 hgn k0 k1 kb0 kb1 hhi
      obtain ⟨rfl, rfl⟩ := heq hQ hk hB.2.1 hB.2.2.1
      obtain rfl := huB c hc hQ
      exact hk2 hQ'
  · have hk := off_inj hg0 hgn k0 k1 ka0 ka1 hlo.symm
    obtain ⟨rfl, rfl⟩ := heq hQ hk hA.2.1 hA.2.2.1
    obtain rfl := huA c hc hQ
    exact hk1 hQ'

/-- **Composite transparency** (the stack rule at two wall pieces of one wall-to-wall chord of
`S₂` meeting at a vertex of `C₁`): the positions just outside the composite bracket face the same
region. -/
theorem composite_transparent {M : Model} (hM : WalkAx M) {F : Set (Set Point)}
    (hF : F ⊆ M.Adm) (hfin : F.Finite) {g : ℝ} (hg0 : 0 ≤ g) (hgn : g < M.W.n)
    {e₁ e₂ : Set Point} (he₁ : e₁ ∈ F) (he₂ : e₂ ∈ F) (hne : e₁ ≠ e₂) {pa py pb : ℕ}
    {ta ty tb : ℝ} (hA : SideAttach M.W e₁ pa ta) (hY₁ : SideAttach M.W e₁ py ty)
    (hY₂ : SideAttach M.W e₂ py ty) (hB : SideAttach M.W e₂ pb tb)
    (hAY : sidePt M.W pa ta ≠ sidePt M.W py ty) (hYB : sidePt M.W py ty ≠ sidePt M.W pb tb)
    (huA : ∀ c ∈ F, SideAttach M.W c pa ta → c = e₁) (huB : ∀ c ∈ F, SideAttach M.W c pb tb → c = e₂)
    (h1 : off M.W.n g (pa + ta) < off M.W.n g (py + ty))
    (h2 : off M.W.n g (py + ty) < off M.W.n g (pb + tb))
    {pM pP : ℕ} {tM tP : ℝ} (hpM : pM < M.W.n) (hpP : pP < M.W.n)
    (htM : tM ∈ Ioo (0 : ℝ) 1) (htP : tP ∈ Ioo (0 : ℝ) 1)
    (hcM : ¬ M.IsCut F (pM + tM)) (hcP : ¬ M.IsCut F (pP + tP))
    (hM1 : off M.W.n g (pM + tM) < off M.W.n g (pa + ta))
    (hP1 : off M.W.n g (pb + tb) < off M.W.n g (pP + tP))
    (hnoM : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (pM + tM) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (pa + ta)))
    (hnoP : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (pb + tb) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (pP + tP)))
    {U U' : Set Point} (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (hf : M.Faces pM tM U) (hf' : M.Faces pP tP U') : U = U' :=
  transparent_closed hM hF hfin hg0 hgn (by linarith)
    (closed_of_pair hM hF hfin hg0 hgn he₁ he₂ hne hA hY₁ hY₂ hB hAY hYB huA huB h1 h2)
    hpM hpP htM htP hcM hcP hM1 hP1 hnoM hnoP hU hU' hf hf'

/-! ## The invariant -/

section Inv

variable (J : Merge.Junction)

/-- **The middle region of a tie of top chords leaving the stretch** (case G, above the two top
chords at the split vertex): two distinct chords of `F₂⁺` through the top of `C₂` attached at a
vertex position inside the right stretch (not its base), with far attachments off the stretch,
and `G` on the same side of both. -/
def TieOut (S₂ : Set (Set Point)) (G : Set Point) : Prop :=
  ∃ (e e' : Set Point) (d : ℕ) (pb pb' : ℕ) (tb tb' : ℝ) (ρ : ℝ),
    e ∈ F₂plus J S₂ ∧ e' ∈ F₂plus J S₂ ∧ e' ≠ e ∧ d ≠ 0 ∧ d < rL1 J + rL2 J ∧
    SideAttach (chainModel J.whole).W e ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ∧
    SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ∧
    SideAttach (chainModel J.whole).W e pb tb ∧ SideAttach (chainModel J.whole).W e' pb' tb' ∧
    sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ∧
    sidePt (chainModel J.whole).W pb' tb' ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ∧
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
        ((rL1 J + rL2 J : ℕ) : ℝ)) ∧
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb' + tb') ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb' + tb') <
        ((rL1 J + rL2 J : ℕ) : ℝ)) ∧
    (ρ = 1 ∨ ρ = -1) ∧ SideOf (chainModel J.whole) ρ e G ∧ SideOf (chainModel J.whole) ρ e' G ∧
    J.right.top ∈ e ∧ J.right.top ∈ e'

/-- **The invariant of the sweep's label** `λ` for the current region `G`: every label of `G` is
`λ`; if `G` has no label, `λ` is a virtual label of `G` or `G` is the middle region of a tie
leaving the stretch (the cases in which the next stretch-anchored cut is found). -/
def Valid (S₂ : Set (Set Point)) (G L : Set Point) : Prop :=
  (∀ V ∈ (chainModel J.right).regions S₂, RLabel J S₂ G V → LabS J S₂ L V) ∧
    ((∀ V, ¬ RLabel J S₂ G V) → VLabel J S₂ G L ∨ TieOut J S₂ G)

/-- **Rule for fused chords, events after the stack pops of tie partners** (λ := the recorded side
of the chord of `S₂`): a virtual label is valid. -/
theorem valid_of_vlabel (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hL : L ∈ (chainModel J.right).regions S₂) (hVL : VLabel J S₂ G L) : Valid J S₂ G L :=
  ⟨fun V hV hR => by
    rcases label_of_vlabel J hP hS₂ hF hG hL hV hVL hR with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h, fun _ => Or.inl hVL⟩

/-- **Rule for faced sides** (top chords, shared chords, the start; λ := the region located in
`N₂`): a label is valid. -/
theorem valid_of_rlabel (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hL : L ∈ (chainModel J.right).regions S₂) (hR : RLabel J S₂ G L) : Valid J S₂ G L :=
  ⟨fun V hV hR' => by
    rcases label_right3 J hP hS₂ hS₂f hG hV hL hR' hR with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h,
    fun hU => absurd hR (hU L)⟩

/-- **The middle region of a tie leaving the stretch** is valid for every `λ`. -/
theorem valid_of_tieOut (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂)) (hT : TieOut J S₂ G) (L : Set Point) :
    Valid J S₂ G L := by
  obtain ⟨e, e', d, pb, pb', tb, tb', ρ, he, he', hne, hd0, hd, hA, hA', hB, hB', hBne, hBne',
    hout, hout', hρ, hS, hS', ht, ht'⟩ := hT
  have hU := tie_unlabelled J hP hS₂ hF he he' hne hd0 hd hA hA' hB hB' hBne hBne' hout hout'
    hρ hG hS hS'
  exact ⟨fun V _ hR => absurd hR (hU V), fun _ => Or.inr ⟨e, e', d, pb, pb', tb, tb', ρ, he, he',
    hne, hd0, hd, hA, hA', hB, hB', hBne, hBne', hout, hout', hρ, hS, hS', ht, ht'⟩⟩

/-- **Queries**: in a valid state the label `λ` answers every query of the region
(`answer_of_label` needs exactly the first half of `Valid`). -/
theorem valid_label {S₂ : Set (Set Point)} {G L : Set Point} (h : Valid J S₂ G L) :
    ∀ V ∈ (chainModel J.right).regions S₂, RLabel J S₂ G V → LabS J S₂ L V := h.1

/-- **Detection from a valid state.**  Let the sweep be at a non-cut position of the `C₁` part
facing `G` with a valid label `λ`.  Then:
* if `G` has a label, every fused chord `h ⊆ c'` attached at a stretch position (not the base or
  the split vertex) with `G` on its side has `c'` touching `λ` (so `h` is a candidate);
* if `G` has no label, either the bracket conclusion holds with `λ` (the next stretch-anchored
  cut is made by a chord of a chord of `S₂` touching `λ`, or at the shared vertex), or `G` is the
  middle of a tie leaving the stretch (the next stretch-anchored cut is made by one of its two
  chords, a top chord in the case of the top of `C₂`). -/
theorem detect_valid (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hL : L ∈ (chainModel J.right).regions S₂) (hvalid : Valid J S₂ G L)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    ((∃ V₀ ∈ (chainModel J.right).regions S₂, RLabel J S₂ G V₀) →
      ∀ (h c' V' : Set Point) (ρ' : ℝ) (d : ℕ) (t : ℝ), (ρ' = 1 ∨ ρ' = -1) →
        h ∈ F₂plus J S₂ → c' ∈ S₂ → h ⊆ c' → d < rL1 J + rL2 J → 0 ≤ t → t < 1 →
        (t = 0 → d ≠ 0 ∧ d ≠ rL1 J) →
        SideAttach (chainModel J.whole).W h
          ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t →
        SideOf (chainModel J.whole) ρ' h G → V' ∈ (chainModel J.right).regions S₂ →
        SideOf (chainModel J.right) ρ' c' V' →
        LabS J S₂ L V' ∧ Chazelle.Chain.TouchesIn (chainModel J.right).D c' V') ∧
    ((∀ V, ¬ RLabel J S₂ G V) →
      (∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ BracketConcl2 J S₂ ρ L
        (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀))) ∨
      TieOut J S₂ G) := by
  refine ⟨fun ⟨V₀, hV₀, hR⟩ h c' V' ρ' d t hρ' hh hc' hhc hd ht0 ht1 hsec hhA hGs hV' hVs => ?_,
    fun hU => ?_⟩
  · have h1 := hvalid.1 V₀ hV₀ hR
    have h2 := label_side_gen2 J hP hS₂ hF hd ht0 ht1 hsec hh hc' hhc hhA hρ' hG
      hV' hV₀ hGs hVs hR
    exact ⟨labS_trans J h1 h2, touches_of_sideOf J hS₂.2.1 hc' hVs⟩
  · rcases hvalid.2 hU with h1 | h1
    · exact Or.inl (detect_unlabelled J hP hS₂ hF hG hL hU h1 hp₀ ht₀ hnc₀ hfG₀ ho₀)
    · exact Or.inr h1

/-! ## Item (b): the partner at a tie of a shared-vertex chord -/

/-- **The kinds of chords of `F₂⁺`**: contained in a chord of `S₂`, horizontal through the shared
vertex (the shared chords), or horizontal through the top of `C₂` (the top chords). -/
theorem F₂plus_cases {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ Merge.augChords J.right) {e : Set Point}
    (he : e ∈ F₂plus J S₂) :
    (∃ c ∈ S₂, e ⊆ c) ∨ (J.shared ∈ e ∧ ∀ z ∈ e, z.2 = J.shared.2) ∨
      (J.right.top ∈ e ∧ ∀ z ∈ e, z.2 = J.right.top.2) := by
  have hvert : ∀ (k : ℕ) (σ : ℝ), J.whole.vertex k ∈ J.whole.chordSet k σ ∧
      ∀ z ∈ J.whole.chordSet k σ, z.2 = (J.whole.vertex k).2 := by
    intro k σ
    refine ⟨Geometry.left_mem_segment _ _, fun z hz => ?_⟩
    rw [Chain.chordSet_eq_hseg] at hz
    exact hz.1
  rcases he with he | ⟨σ, -, -, rfl⟩
  · rcases J.fusion_subset_image ∅ S₂ he with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | hsh
    · rw [empty_union] at hc
      left
      refine ⟨c, hc, ?_⟩
      obtain ⟨y, a, b, hH, -, hcdef, hl, hr⟩ := Merge.augChords_spec (hS₂ hc)
      obtain ⟨-, -, -, hrd⟩ := J.ends_right (hS₂ hc)
      show Merge.shoot J.whole (Merge.lend c) 1 ⊆ c
      rw [hl, hcdef]
      rw [hr] at hrd
      exact Merge.shoot_subset_pos J.whole hH.lt hrd
    · rw [empty_union] at hc
      left
      refine ⟨c, hc, ?_⟩
      obtain ⟨y, a, b, hH, -, hcdef, hl, hr⟩ := Merge.augChords_spec (hS₂ hc)
      obtain ⟨-, hld, -, -⟩ := J.ends_right (hS₂ hc)
      show Merge.shoot J.whole (Merge.rend c) (-1) ⊆ c
      rw [hr, hcdef]
      rw [hl] at hld
      exact Merge.shoot_subset_neg J.whole hH.lt hld
    · obtain ⟨σ, -, -, rfl⟩ := hsh
      right; left
      obtain ⟨h1, h2⟩ := hvert J.m₁ σ
      have hv : J.whole.vertex J.m₁ = J.shared := rfl
      rw [hv] at h1 h2
      exact ⟨h1, h2⟩
  · right; right
    obtain ⟨h1, h2⟩ := hvert (J.m₁ + J.right.topIdx) σ
    have hv : J.whole.vertex (J.m₁ + J.right.topIdx) = J.right.top := by
      rw [Merge.Junction.whole_vertex_add]; rfl
    rw [hv] at h1 h2
    exact ⟨h1, h2⟩

/-- Two admissible chords of the model of `C` sharing two distinct points off the domain are
equal. -/
theorem eq_of_two_ends {M : Model} (hM : WalkAx M) {f f' : Set Point} (hf : f ∈ M.Adm)
    (hf' : f' ∈ M.Adm) {x y : Point} (hxy : x ≠ y) (hx : x ∈ f) (hy : y ∈ f) (hx' : x ∈ f')
    (hy' : y ∈ f') (hxD : x ∉ M.D) (hyD : y ∉ M.D) : f = f' := by
  have key : ∀ {c : Set Point}, c ∈ M.Adm → x ∈ c → y ∈ c → c = Chazelle.segment x y := by
    intro c hc hxc hyc
    obtain ⟨a, b, -, hcab, hend⟩ := end_of_not_mem hM hc
    rcases hend x hxc hxD with rfl | rfl <;> rcases hend y hyc hyD with rfl | rfl
    · exact absurd rfl hxy
    · exact hcab
    · rw [hcab, Geometry.segment_comm]
    · exact absurd rfl hxy
  rw [key hf hx hy, key hf' hx' hy']

/-- **Item (b), the tie case.**  Let `f` be a chord of `F₂⁺` through the shared vertex,
horizontal there (a shared chord, or a piece through the shared vertex), attached at a vertex
position of the right stretch (not its base or the split vertex) where a second chord `f'` of
`F₂⁺` is attached.  Then `f'` is contained in a chord of `S₂`: the middle region of the tie then
has a virtual label through `f'`. -/
theorem shared_tie_partner (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {f f' : Set Point}
    (hf : f ∈ F₂plus J S₂) (hf' : f' ∈ F₂plus J S₂) (hne : f' ≠ f)
    (hv : J.shared ∈ f) (hvy : ∀ z ∈ f, z.2 = J.shared.2) {d : ℕ} (hd : d < rL1 J + rL2 J)
    (hd0 : d ≠ 0)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hfA' : SideAttach (chainModel J.whole).W f'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0) :
    ∃ c ∈ S₂, f' ⊆ c := by
  have hC := corr_right0 J hP hS₂ hS₂f
  have hM := hC.hM
  set B := sidePt (chainModel J.whole).W
    ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 with hBdef
  have hBD : B ∉ (chainModel J.whole).D :=
    hM.trace _ (Nat.mod_lt _ hC.n_pos) 0 le_rfl zero_le_one
  have hBv : B ≠ J.shared := by
    intro h
    apply off_shared_out J hP hS₂ hS₂f (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h
    rw [hC.off_M hd le_rfl zero_lt_one]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    have : (d : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    constructor <;> linarith
  have hvD : J.shared ∉ (chainModel J.whole).D := by
    show J.shared ∉ J.whole.dom
    refine J.not_mem_whole_dom_of_right (J.right.vertex_snd_le_top (Nat.zero_le _) |>.trans_eq'
      (by rw [← Merge.Junction.right_vertex_zero])) ?_
    exact fun h => J.right.not_mem_set_of_mem_dom h J.shared_mem_right
  have hBf : B ∈ f := hfA.2.2.2.1
  have hBf' : B ∈ f' := hfA'.2.2.2.1
  have hsame : J.shared ∈ f' → False := fun hv' =>
    hne (eq_of_two_ends hM (hC.hF hf') (hC.hF hf) (Ne.symm hBv) hv' hBf' hv hBf hvD hBD)
  rcases F₂plus_cases J hS₂ hf' with h | ⟨hv', -⟩ | ⟨htop, hty⟩
  · exact h
  · exact (hsame hv').elim
  · exfalso
    have h1 : B.2 = J.shared.2 := hvy B hBf
    have h2 : B.2 = J.right.top.2 := hty B hBf'
    have htv : J.shared = J.right.top :=
      shared_eq_top_of_snd J (show J.shared.2 = J.right.top.2 by rw [← h1, h2]).ge
    exact hsame (htv ▸ htop)

end Inv

end Sweep

end

end Chazelle.Core
