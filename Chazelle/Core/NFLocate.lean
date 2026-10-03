module

public import Chazelle.Core.NFLocateMath

/-!
# Double identification on the RAM (WP-C, target 2)

`locStmt dirS` answers a query of `LocateSpec` (band `bLocate`, `lr i = 50000 + i`: `lr 0` model
descriptor, `lr 1` normal form, `lr 2`, `lr 3` the query position; output `lr 4`):

1. `dirS`: a **direction procedure** (contract `DirOK`) writes the direction code of the query
   edge (`WalkKey.dirCode`) into register `10502`; it is the only part that depends on the model
   (interior or chain walk), see `NFLocateDir`;
2. `locSetup`: copy the query into `10500`, `10501` and read the header of the normal form (arc
   count `A` into `10504`, arc area `AB` into `10503`, sequence table `SB` into `10505` and the
   search inputs `lr 103`, `lr 104`);
3. `SearchR.searchStmt WalkKey.keyCmp`: the binary search of the sequence table for the
   partition point `t` of `WalkKey.KeyPred` (target 1 gives its comparison contract);
4. `locFinish`: answer the arc at position `t - 1` of the table, or at `A - 1` if `t = 0`.

`locate_exec` proves the postcondition of `LocateSpec` for the model and normal form of the
precondition, under the hypotheses the machine needs (see the module `NFLocateSpec` for the
discussion): positions of the walk proper (query and arc starts), the normal form readable below
the allocator, and the WP-B fact `NFLoc.ArcCoverSpec`.
-/

namespace Chazelle.Core

namespace NFLoc

open Machine Machine.Stmt Programs SignK SearchR WalkKey
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## Frames -/

/-- A register-frame (`FrameB`) whose written registers lie in the bands `S` and avoid `ALLOC` is
a `Frame S`. -/
theorem frame_of_frameB {B : ℕ → Bool} {S : Finset ℕ} {c c' : Config} (h : FrameB B c c')
    (hB : ∀ r, B r = true → bandOf r ∈ S ∧ r ≠ ALLOC) (k : ℕ) : Frame S c c' k := by
  have hA : B ALLOC = false := by
    by_contra h'
    exact (hB ALLOC (by simpa using h')).2 rfl
  have hal := h.1 ALLOC hA
  refine ⟨fun r hr _ => h.1 r ?_, fun r hr => h.2.1 r ?_, fun a _ => by rw [h.2.2.1],
    fun a _ => by rw [h.2.2.2.1], h.2.2.2.2, by rw [hal], by rw [hal]; omega⟩
  · by_contra h'
    exact hr (hB r (by simpa using h')).1
  · by_contra h'
    exact hr (hB r (by simpa using h')).1

/-! ## The direction procedure -/

/-- The registers a direction procedure may write: `10000 … 10502` (the sign kernel and the
answer) and `lr 30 … lr 99`. -/
def Bdir (r : ℕ) : Bool := decide (10000 ≤ r ∧ r < 10503) || decide (50030 ≤ r ∧ r < 50100)

/-- **Contract of a direction procedure** under the precondition `DPre`: at most `κd` steps,
writes only `Bdir`, and leaves in `10502` the direction code of the query edge `lr 2` of the model
described at `lr 0`. -/
def DirOK (dirS : Stmt) (κd : ℕ) (DPre : Polygon → ℕ → Config → Prop) : Prop :=
  ∀ P W c, WordsBounded W c → DPre P W c →
    ∃ c' k, Exec P W dirS c c' k ∧ k ≤ κd ∧ FrameB Bdir c c' ∧
      ∀ M, ModelDescAt c.nmem (c.nreg 50000) (Qof P) M →
        c'.nreg 10502 = dirCode M (c.nreg 50002)

/-! ## The program -/

/-- Copy the query, read the header of the normal form. -/
def locSetup : Stmt := block [.copyN 10500 50002, .copyN 10501 50003, .constN 50020 1,
  .addN 50021 50001 50020, .loadN 10504 50021, .addN 50021 50021 50020, .addN 50021 50021 50020,
  .addN 50021 50021 50020, .loadN 10503 50021, .addN 50021 50021 50020, .addN 50021 50021 50020,
  .loadN 10505 50021, .copyN 50103 10505, .copyN 50104 10504]

/-- Answer the table entry at `t - 1`, or at `A - 1` if `t = 0`. -/
def locFinish : Stmt :=
  .seq (.instr (.constN 50020 1))
    (.seq (.ifLtN 50105 50020 (.instr (.subN 50021 10504 50020))
        (.instr (.subN 50021 50105 50020)))
      (block [.addN 50022 10505 50021, .loadN 50004 50022]))

/-- **Double identification** with the direction procedure `dirS`. -/
def locStmt (dirS : Stmt) : Stmt :=
  .seq dirS (.seq locSetup (.seq (searchStmt keyCmp) locFinish))

/-- The cost bound: `(κd + 340) (⌈log₂ A⌉ + 1)`. -/
def locCost (κd A : ℕ) : ℕ := (κd + 340) * (Nat.clog 2 A + 1)

/-- The registers written by `locSetup` and `locFinish`. -/
def Bloc (r : ℕ) : Bool :=
  decide (10500 ≤ r ∧ r < 10506) || decide (50000 ≤ r ∧ r < 50030) ||
    decide (50100 ≤ r ∧ r < 50117)

theorem wr_locSetup : wr Bloc locSetup = true := by decide

theorem wr_locFinish : wr Bloc locFinish = true := by decide

theorem Bloc_band (r : ℕ) (h : Bloc r = true) : bandOf r ∈ ({bLocate, bSign} : Finset ℕ) ∧
    r ≠ ALLOC := by
  unfold Bloc at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  unfold bandOf bLocate bSign ALLOC
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem Bdir_band (r : ℕ) (h : Bdir r = true) : bandOf r ∈ ({bLocate, bSign} : Finset ℕ) ∧
    r ≠ ALLOC := by
  unfold Bdir at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  unfold bandOf bLocate bSign ALLOC
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The finishing block. -/
theorem locFinish_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W)
    {A SB t : ℕ} (hA : c.nreg 10504 = A) (hSB : c.nreg 10505 = SB) (ht : c.nreg 50105 = t)
    (h0 : 0 < A) (htA : t ≤ A) (hroom : SB + A ≤ W) :
    ∃ c' k, Exec P W locFinish c c' k ∧ k ≤ 6 ∧
      c'.nreg 50004 = c.nmem (SB + (if 0 < t then t - 1 else A - 1)) := by
  have w₁ := WordsBounded.upd_nreg hw hW c.pc (r := 50020)
  refine spec_seq ⟨_, _, Exec.constN hw 50020 1 hW, ?_⟩
  by_cases h : t < 1
  · refine spec_seq (spec_ifLtN_true (by config_simp; omega)
      (spec_instr (Exec.subN w₁ 50021 10504 50020) fun hw₂ => ?_))
    exec_block
    · config_simp; omega
    · refine ⟨by omega, ?_⟩
      config_simp
      rw [ite_eq_right (by omega), hSB, hA]
  · refine spec_seq (spec_ifLtN_false (by config_simp; omega)
      (spec_instr (Exec.subN w₁ 50021 50105 50020) fun hw₂ => ?_))
    exec_block
    · config_simp; omega
    · refine ⟨by omega, ?_⟩
      config_simp
      rw [ite_eq_left (by omega), hSB, ht]

/-! ## Uniqueness of what the layout determines -/

theorem aRec_ext {a b : ARec} (h1 : a.reg = b.reg) (h2 : a.s.edge = b.s.edge)
    (h3 : a.s.hgt = b.s.hgt) (h4 : a.e.edge = b.e.edge) (h5 : a.e.hgt = b.e.hgt) : a = b := by
  obtain ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ := a
  obtain ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ := b
  simp_all

theorem cRec_ext {a b : CRec} (h1 : a.h = b.h) (h2 : a.lp = b.lp) (h3 : a.rp = b.rp)
    (h4 : a.up = b.up) (h5 : a.dn = b.dn) : a = b := by
  obtain ⟨_, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _⟩ := b
  simp_all

/-- The layout determines the arc records. -/
theorem nfAt_arcs_eq {m : ℕ → ℕ} {B : ℕ} {N N' : NF} (h : NFAt m B N) (h' : NFAt m B N') :
    N'.arcs = N.arcs := by
  have hl : N'.arcs.length = N.arcs.length := h'.2.1.symm.trans h.2.1
  apply List.ext_getElem hl
  intro j hj hj'
  have e := h.2.2.2.2.2.2.1 j hj'
  have e' := h'.2.2.2.2.2.2.1 j hj
  have a1 : N.arc j = N.arcs[j] := getD_of_lt _ hj'
  have a2 : N'.arc j = N'.arcs[j] := getD_of_lt _ hj
  rw [← a1, ← a2]
  exact aRec_ext (e'.1.symm.trans e.1) (e'.2.1.symm.trans e.2.1) (e'.2.2.1.symm.trans e.2.2.1)
    (e'.2.2.2.1.symm.trans e.2.2.2.1) (e'.2.2.2.2.symm.trans e.2.2.2.2)

/-- The layout determines the chord records. -/
theorem nfAt_chords_eq {m : ℕ → ℕ} {B : ℕ} {N N' : NF} (h : NFAt m B N) (h' : NFAt m B N') :
    N'.chords = N.chords := by
  have hl : N'.chords.length = N.chords.length := h'.1.symm.trans h.1
  apply List.ext_getElem hl
  intro j hj hj'
  have e := h.2.2.2.2.2.1 j hj'
  have e' := h'.2.2.2.2.2.1 j hj
  have a1 : N.chord j = N.chords[j] := getD_of_lt _ hj'
  have a2 : N'.chord j = N'.chords[j] := getD_of_lt _ hj
  rw [← a1, ← a2]
  exact cRec_ext (e'.1.symm.trans e.1) (e'.2.1.symm.trans e.2.1) (e'.2.2.1.symm.trans e.2.2.1)
    (e'.2.2.2.1.symm.trans e.2.2.2.1) (e'.2.2.2.2.symm.trans e.2.2.2.2)

/-- The chord family depends only on the chord records. -/
theorem nf_F_eq {N N' : NF} (h : N'.chords = N.chords) (M : Model) (Q : Polygon) :
    N'.F M Q = N.F M Q := by
  unfold NF.F; rw [h]

/-- Arc records depend only on the arc list. -/
theorem nf_arc_eq {N N' : NF} (h : N'.arcs = N.arcs) (j : ℕ) : N'.arc j = N.arc j := by
  unfold NF.arc; rw [h]

/-! ## Correctness of the procedure -/

/-- On table entries, the predicate of the search is `KeyPred`. -/
theorem cmpPr_eq {P : Polygon} {M : Model} {N : NF} {m : ℕ → ℕ} {B : ℕ} (hN : NFAt m B N)
    (x : WPos) (hx : ProperPos M (Qof P) P.n x)
    (hst : ∀ j, j < N.arcs.length → ProperPos M (Qof P) P.n (N.arc j).s) {j : ℕ}
    (hj : j < N.arcs.length) :
    cmpPr P x (dirCode M x.edge) (m (B + 4)) N.arcs.length m j = true ↔
      KeyPred M (Qof P) x (N.arc j).s := by
  unfold cmpPr
  rw [ite_eq_left hj]
  obtain ⟨-, e1, e2, -⟩ := hN.2.2.2.2.2.2.1 j hj
  have hs : (⟨m (m (B + 4) + 5 * j + 1), m (m (B + 4) + 5 * j + 2)⟩ : WPos) = (N.arc j).s := by
    rw [e1, e2]
  rw [hs]
  exact keyDec_iff hx (hst j hj)

/-- **Double identification meets its postcondition** (for the model and normal form of the
precondition) in at most `(κd + 340) (⌈log₂ A⌉ + 1)` steps, writing the bands `bLocate`, `bSign`
(and fresh memory, for the table of powers of the search). -/
theorem locate_exec {dirS : Stmt} {κd : ℕ} {DPre : Polygon → ℕ → Config → Prop}
    (hdir : DirOK dirS κd DPre) (hcov : ArcCoverSpec) {P : Polygon} {W : ℕ} {c : Config}
    (hw : WordsBounded W c) (hD : DPre P W c) (hG : GoodEnv P) (hW : P.n + 3 ≤ W)
    {M : Model} {N : NF} (hM : ModelDescAt c.nmem (c.nreg 50000) (Qof P) M) (hGM : GoodModel M)
    (hN : NFAt c.nmem (c.nreg 50001) N) (hNF : IsNF M (Qof P) N)
    (hx : ProperPos M (Qof P) P.n ⟨c.nreg 50002, c.nreg 50003⟩)
    (hst : ∀ j, j < N.arcs.length → ProperPos M (Qof P) P.n (N.arc j).s)
    (hB : c.nreg 50001 + 7 ≤ c.nreg ALLOC)
    (hAB : c.nmem (c.nreg 50001 + 4) + 5 * N.arcs.length ≤ c.nreg ALLOC)
    (hSB : c.nmem (c.nreg 50001 + 6) + N.arcs.length ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + locCost κd N.arcs.length ≤ W) :
    ∃ c' k, Exec P W (locStmt dirS) c c' k ∧ k ≤ locCost κd N.arcs.length ∧
      Frame {bLocate, bSign} c c' k ∧ c'.nreg 50004 < N.arcs.length ∧
      (¬ M.IsCut (N.F M (Qof P)) (M.key (Qof P) ⟨c.nreg 50002, c.nreg 50003⟩) →
        N.F M (Qof P) = ∅ ∨ sideInArc (M.key (Qof P) (N.arc (c'.nreg 50004)).s)
          (M.key (Qof P) (N.arc (c'.nreg 50004)).e) (M.key (Qof P) ⟨c.nreg 50002, c.nreg 50003⟩)) ∧
      (M.IsCut (N.F M (Qof P)) (M.key (Qof P) ⟨c.nreg 50002, c.nreg 50003⟩) →
        M.key (Qof P) (N.arc (c'.nreg 50004)).s = M.key (Qof P) ⟨c.nreg 50002, c.nreg 50003⟩ ∨
        M.key (Qof P) (N.arc (c'.nreg 50004)).e = M.key (Qof P) ⟨c.nreg 50002, c.nreg 50003⟩) := by
  set B := c.nreg 50001 with hBdef
  set A := N.arcs.length with hAdef
  set AB := c.nmem (B + 4) with hABdef
  set SB := c.nmem (B + 6) with hSBdef
  set x : WPos := ⟨c.nreg 50002, c.nreg 50003⟩ with hxdef
  set A₀ := c.nreg ALLOC with hA₀
  have hA1 : c.nmem (B + 1) = A := hN.2.1
  have hsl : N.seq.length = A := seq_length hNF
  have hseq : ∀ i, i < A → c.nmem (SB + i) = N.seq.getD i 0 := fun i hi =>
    hN.2.2.2.2.2.2.2.2.1 i (by omega)
  -- the covering facts
  obtain ⟨hcov1, hcov2⟩ := hcov M (Qof P) (N.F M (Qof P)) hGM hNF.1
  have hA0 : 0 < A := by
    obtain ⟨U, hU, a, b, hab⟩ := hcov1
    obtain ⟨j, hj, -⟩ := listed_of_isArc hNF hU hab
    omega
  have hL : 1 ≤ Nat.clog 2 A + 1 := by omega
  have hcostW : c.nreg ALLOC + (κd + 20 + searchCost 275 A) ≤ W := by
    have : κd + 20 + searchCost 275 A ≤ locCost κd A := by
      unfold locCost searchCost
      have h1 := Nat.le_mul_of_pos_right κd hL
      have h2 : (κd + 340) * (Nat.clog 2 A + 1) =
          κd * (Nat.clog 2 A + 1) + 340 * (Nat.clog 2 A + 1) := Nat.add_mul _ _ _
      omega
    omega
  -- 1. the direction
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, hd₁⟩ := hdir P W c hw hD
  have d₁ := hd₁ M hM
  have w₁ := e₁.wb_right
  have b1 : c₁.nreg 50001 = B := f₁.1 _ (by decide)
  have b2 : c₁.nreg 50002 = c.nreg 50002 := f₁.1 _ (by decide)
  have b3 : c₁.nreg 50003 = c.nreg 50003 := f₁.1 _ (by decide)
  have al₁ : c₁.nreg ALLOC = A₀ := f₁.1 _ (by decide)
  have m₁ : c₁.nmem = c.nmem := f₁.2.2.1
  -- 2. the setup
  obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : ∃ c₂ k₂, Exec P W locSetup c₁ c₂ k₂ ∧ k₂ = 14 ∧
      (c₂.nreg 10500 = c.nreg 50002 ∧ c₂.nreg 10501 = c.nreg 50003 ∧
        c₂.nreg 10502 = c₁.nreg 10502 ∧ c₂.nreg 10503 = AB ∧ c₂.nreg 10504 = A ∧
        c₂.nreg 10505 = SB ∧ c₂.nreg 50103 = SB ∧ c₂.nreg 50104 = A) := by
    unfold locSetup
    exec_block
    · omega
    · config_simp; rw [b1]; omega
    · config_simp; rw [b1]; omega
    · config_simp; rw [b1]; omega
    · config_simp; rw [b1]; omega
    · config_simp; rw [b1]; omega
    · config_simp; rw [b1]; omega
    · refine ⟨rfl, ?_⟩
      config_simp
      rw [b1, b2, b3, m₁]
      exact ⟨rfl, rfl, rfl, hA1, rfl, rfl, hA1⟩
  obtain ⟨q500, q501, q502, q503, q504, q505, q103, q104⟩ := q
  have w₂ := e₂.wb_right
  have f₂ := exec_frameB e₂ wr_locSetup
  have al₂ : c₂.nreg ALLOC = A₀ := (f₂.1 _ (by decide)).trans al₁
  have m₂ : c₂.nmem = c.nmem := f₂.2.2.1.trans m₁
  -- 3. the search
  set d := dirCode M x.edge with hd
  have hJ₂ : CmpJ x d AB A SB A₀ c.nmem c₂ :=
    ⟨q500, q501, by rw [q502, d₁], q503, q504, q505, fun a _ => by rw [m₂]⟩
  have hcmp := keyCmp_predOK hG hW x hx.2.2 d AB A SB A₀ c.nmem hAB (by omega)
  have hpr : ∀ i, i < A → (cmpPr P x d AB A c.nmem (c.nmem (SB + i)) = true ↔
      KeyPred M (Qof P) x (N.arc (N.seq.getD i 0)).s) := fun i hi => by
    rw [hseq i hi]
    exact cmpPr_eq hN x hx hst (seq_lt hNF hi)
  obtain ⟨c₃, k₃, e₃, hk₃, hJ₃, hF₃, ht₃, hpre₃, hpost₃⟩ := searchStmt_exec hcmp
    (by decide) w₂ hJ₂ (by rw [al₂]; exact cmpJ_stable x d AB A SB A₀ c.nmem)
    (by rw [q103, q104, al₂]; exact hSB)
    (fun i j hij hj hprj => by
      rw [q103, m₂] at hprj ⊢
      rw [q104] at hj
      exact (hpr i (by omega)).2 (KeyPred.mono ((hpr j hj).1 hprj) (seq_sorted hNF hij hj)))
    (by rw [al₂, q104]; omega)
  rw [q104] at ht₃ hk₃ hpost₃
  rw [q103, m₂] at hpre₃ hpost₃
  obtain ⟨-, -, -, -, h504, h505, hm₃⟩ := hJ₃
  -- 4. the answer
  obtain ⟨c₄, k₄, e₄, hk₄, hr₄⟩ := locFinish_exec (P := P) c₃ e₃.wb_right (by omega) h504 h505 rfl
    hA0 ht₃ (by omega)
  set t := c₃.nreg 50105 with htdef
  have hpos : (if 0 < t then t - 1 else A - 1) < A := by split_ifs <;> omega
  rw [hm₃ _ (by omega), hseq _ hpos] at hr₄
  have hpick := locate_pick (fun y hy => hcov2 y hy) hNF x hA0 ht₃
    (fun i hi => (hpr i (by omega)).1 (hpre₃ i hi))
    (fun hi hk => by
      have := (hpr t hi).2 hk
      rw [hpost₃ hi] at this
      exact Bool.false_ne_true this)
  -- frames and cost
  have F₁ := frame_of_frameB f₁ Bdir_band k₁
  have F₂ := frame_of_frameB f₂ Bloc_band k₂
  have F₄ := frame_of_frameB (exec_frameB e₄ wr_locFinish) Bloc_band k₄
  refine ⟨c₄, k₁ + (k₂ + (k₃ + k₄)), .seq e₁ (.seq e₂ (.seq e₃ e₄)), ?_, ?_, ?_⟩
  · have : κd + 20 + searchCost 275 A ≤ locCost κd A := by
      unfold locCost searchCost
      have h1 := Nat.le_mul_of_pos_right κd hL
      have h2 : (κd + 340) * (Nat.clog 2 A + 1) =
          κd * (Nat.clog 2 A + 1) + 340 * (Nat.clog 2 A + 1) := Nat.add_mul _ _ _
      omega
    omega
  · exact (F₁.trans (F₂.trans (hF₃.trans F₄))).mono (by simp) le_rfl
  · rw [hr₄]
    exact hpick


end

end NFLoc

end Chazelle.Core
