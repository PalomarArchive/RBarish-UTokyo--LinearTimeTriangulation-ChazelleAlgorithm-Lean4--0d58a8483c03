module

public import Chazelle.Refinement.L41Level

/-!
# Refinement of Lemma 4.1, part 6: the merge tree

`tree_log`: under the hypotheses of `L41.tree_exec`, every observed run of `treeS hook` logs
the merges of the model's merge tree (`Alg.Tree`) from the current level, and the single node
left holds the root of the model.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge
  Finset

@[expose] public section

theorem treeS_hook_fill (sM : Stmt) : (treeS hook).fill sM = treeS sM := by
  simp only [treeS, fill_whileLtN, levelS_hook_fill]

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **The merge tree, observed.** -/
theorem tree_log (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = Qof P → Ok P (chainModel C))
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ c₀ c₁ k₀ ev, MergePre X Ok P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev)
    {cs : Config} {As hp hX Gl a L : ℕ}
    (s32 : cs.nreg 160032 = Gl) (s00 : cs.nreg 160000 = hX)
    (s24 : cs.nreg 160024 = 1) (s80 : cs.nreg 160080 = 2) (s81 : cs.nreg 160081 = 5)
    (s83 : cs.nreg 160083 = 3) (s84 : cs.nreg 160084 = 4)
    (hGcap : Gl ≤ X.cap P cs.nmem hX) (hGW : Gl ≤ W)
    (f : ℕ) (ns : List Shp) (γ₀ : ℕ) (c : Config) (hf : ns.length ≤ f)
    (hst : TreeSt P W X cs As hp hX Gl a L ns γ₀ c)
    (hbud : c.nreg ALLOC + totCost κ F G H Gl f ns γ₀ ≤ W)
    (nodes : List Alg.Node) (hcorr : Corr nodes ns)
    (hLD : LevelD P c.nmem (c.nreg 160066) ns nodes)
    {c' : Config} {k : ℕ} {Lg : List Call}
    (e : ExecH P W (Exec P W sM) (treeS hook) c c' k Lg) :
    ∃ evs r, Alg.Tree (Step P) (Qof P) Gl γ₀ nodes evs r ∧ LogDec P (Lg.map Call.io) evs ∧
      ∃ ns' γ', TreeSt P W X cs As hp hX Gl a L ns' γ' c' ∧ ns'.length = 1 ∧
        Corr [r] ns' ∧ NodeD P c'.nmem (c'.nmem (c'.nreg 160066 + 1)) (nd ns' 0).1
          (nd ns' 0).2.1 r.S := by
  have hAl : ALLOC = 9999 := rfl
  -- the invariant: a level of the model, and the merges done so far, extendable to a tree
  let I : Config → List (Config × Config) → Prop := fun c₁ l =>
    ∃ f₁ ns₁ γ₁ nodes₁ evs₁, ns₁.length ≤ f₁ ∧ TreeSt P W X cs As hp hX Gl a L ns₁ γ₁ c₁ ∧
      c₁.nreg ALLOC + totCost κ F G H Gl f₁ ns₁ γ₁ ≤ W ∧ Corr nodes₁ ns₁ ∧
      LevelD P c₁.nmem (c₁.nreg 160066) ns₁ nodes₁ ∧ LogDec P l evs₁ ∧
      ∀ evs' r, Alg.Tree (Step P) (Qof P) Gl γ₁ nodes₁ evs' r →
        Alg.Tree (Step P) (Qof P) Gl γ₀ nodes (evs₁ ++ evs') r
  have hI0 : I c [] := ⟨f, ns, γ₀, nodes, [], hf, hst, hbud, hcorr, hLD, List.Forall₂.nil,
    fun _ _ h => by simpa using h⟩
  -- one level
  have hstep : ∀ c l c₁ k₁ L₁, I c l → c.nreg 160024 < c.nreg 160014 →
      ExecH P W (Exec P W sM) (levelS hook) c c₁ k₁ L₁ → I c₁ (l ++ L₁.map Call.io) := by
    rintro c l c₁ k₁ L₁ ⟨f, ns, γ₀', nodes, evs, hf, hst, hbud, hcorr, hLD, hlog, hext⟩ htst e₁
    obtain ⟨hw, h14, h33, ⟨B, h66, hB, hL⟩, hc, hj1, ha, hsum, hγ, hγ1, hone, hclog, hAs, hm,
      hrm, ho, hr, hrr, hX', hcap'⟩ := hst
    have cr : ∀ r, 160000 ≤ r → r < 170000 → ¬ LvRG r → c.nreg r = cs.nreg r := fun r a b h =>
      hr r (bandOK_l41 a b) h (by rw [hAl]; omega)
    have nl : ∀ r, (r < 160035 ∨ (160056 < r ∧ r < 160062) ∨ (160067 < r ∧ r < 160090)) →
        r ≠ 160014 → r ≠ 160033 → r ≠ 160034 → ¬ LvRG r := by
      intro r h1 h2 h3 h4 h5
      unfold LvRG PairRG DescRG RbRG at h5; omega
    have c24 : c.nreg 160024 = 1 := by
      rw [cr _ (by omega) (by omega) (nl _ (by omega) (by omega) (by omega) (by omega))]
      exact s24
    rw [c24, h14] at htst
    have hj2 : 2 ≤ ns.length := by omega
    cases f with
    | zero => omega
    | succ f =>
    have hlen : ¬ ns.length ≤ 1 := by omega
    set t := lvTgt Gl ns.length γ₀' with ht
    have hcl := clog_half hj2
    have hcl1 : 1 ≤ Nat.clog 2 ns.length := by omega
    have hfl : fuseLoss = 1 := rfl
    have htg : γ₀' + fuseLoss ≤ t := by
      rw [ht]; unfold lvTgt; split_ifs <;> omega
    have htot : totCost κ F G H Gl (f + 1) ns γ₀' = lvCost κ F G H ns γ₀' + 2 +
        totCost κ F G H Gl f (pairUp ns t) t := by
      rw [totCost, ite_eq_right_of_eq_false _ _ (eq_false hlen)]
    have hbud' : c.nreg ALLOC + lvCost κ F G H ns γ₀' ≤ W := by omega
    have cv : ∀ r, (r < 160035 ∨ (160067 < r ∧ r < 160090)) → 160000 ≤ r →
        r ≠ 160014 → r ≠ 160033 → r ≠ 160034 → c.nreg r = cs.nreg r :=
      fun r h1 h2 h3 h4 h5 => cr r h2 (by omega) (nl r (by omega) h3 h4 h5)
    have c32 : c.nreg 160032 = Gl := by
      rw [cv _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s32
    have c00 : c.nreg 160000 = hX := by
      rw [cv _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s00
    have c80 : c.nreg 160080 = 2 := by
      rw [cv _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s80
    have c81 : c.nreg 160081 = 5 := by
      rw [cv _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s81
    have c83 : c.nreg 160083 = 3 := by
      rw [cv _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s83
    have c84 : c.nreg 160084 = 4 := by
      rw [cv _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s84
    obtain ⟨c1, k1', e1, hk1, hw1, hA1, hA1', l14, l33, ⟨B', l66, hB', hL'⟩, lm, lrm, lo, lr,
        lrr, lX, lcap⟩ :=
      level_exec hG hWh hWn hMM hXc hOk hw (A0 := c.nreg ALLOC) (B := B) (hp := hp) (hX := hX)
        (γ₀ := γ₀') (Gl := Gl) (ns := ns) hj2 rfl h66 h14 h33 c32 c00 c24 c80 c81 c83 c84
        hL hc hB hγ hγ1 hX' (by rw [hcap']; omega) htg (by omega) hbud'
    have e₁' : Exec P W (levelS sM) c c₁ k₁ := by rw [← levelS_hook_fill]; exact e₁.erase
    obtain ⟨rfl, rfl⟩ := e₁'.det e1
    -- the model's level
    obtain ⟨evsL, outs, hPL, hlogL, hcorr', hLD'⟩ :=
      level_log hG hWh hWn hMM hXc hOk hStep hw (A0 := c.nreg ALLOC) (B := B) (hp := hp)
        (hX := hX) (γ₀ := γ₀') (Gl := Gl) (ns := ns) (nodes := nodes) hj2 rfl h66 h14 h33 c32 c00
        c24 c80 c81 c83 c84 hL hc hB hγ hγ1 hX' (by rw [hcap']; omega) htg (by omega) hbud'
        hcorr (by rw [← h66]; exact hLD) e₁
    have hlen' : (pairUp ns t).length = (ns.length + 1) / 2 := pairUp_length ns t
    have hγt : γ₀' ≤ t := by omega
    have hst1 : TreeSt P W X cs As hp hX Gl a L (pairUp ns t) t c₁ := by
      refine ⟨hw1, l14, l33, ⟨B', l66, hB', hL'⟩, consec_pairUp t hc, by omega,
        by rw [nd_pairUp_zero ns t (by omega)]; exact ha, by rw [pairUp_sum]; exact hsum,
        pairUp_gran hγ hγt, pairUp_gran_pos hγ1 (by omega), fun h => ?_, ?_, by omega,
        fun x hx => by rw [lm x (by omega)]; exact hm x hx,
        fun x hx => by rw [lrm x (by omega)]; exact hrm x hx, by rw [lo, ho],
        fun r h1 h2 h3 => by rw [lr r h1 h2 h3]; exact hr r h1 h2 h3,
        fun r h1 h2 => by rw [lrr r h1 h2]; exact hrr r h1 h2, lX, by rw [lcap, hcap']⟩
      · rw [nd_pairUp_merge ns t 0 (by omega)]
        simp only [ht]; unfold lvTgt; rw [ite_eq_left (by omega)]
      · rw [hlen']
        rw [ht]; unfold lvTgt; split_ifs with h3
        · have : (ns.length + 1) / 2 = 1 := by omega
          rw [this, Nat.clog_one_right]; omega
        · omega
    refine ⟨f, pairUp ns t, t, outs, evs ++ evsL, by omega, hst1, by omega, hcorr', hLD',
      hlog.append hlogL, fun evs' r htr => ?_⟩
    have hlt : Alg.levelTarget Gl nodes.length γ₀' = t := by rw [hcorr.length]; rfl
    rw [List.append_assoc]
    exact hext _ r (.level (by rw [hcorr.length]; exact hj2) (by rw [hlt]; exact hPL)
      (by rw [hlt]; exact htr))

  obtain ⟨⟨f₁, ns₁, γ₁, nodes₁, evs₁, hf₁, hst₁, -, hcorr₁, hLD₁, hlog₁, hext⟩, htest⟩ :=
    ExecH.whileLtN_log (P := P) (W := W) (R := Exec P W sM) (a := 160024) (b := 160014)
      (body := levelS hook) I hstep k e hI0
  -- the end: a single node
  have hst₁' := hst₁
  obtain ⟨-, h14₁, -, -, -, hj₁, -, -, -, -, -, -, -, -, -, -, hr₁, -⟩ := hst₁'
  have h24 : c'.nreg 160024 = 1 := by
    rw [hr₁ _ (bandOK_l41 (by omega) (by omega))
      (by unfold LvRG PairRG DescRG RbRG; omega) (by rw [hAl]; omega)]; exact s24
  have h1 : ns₁.length = 1 := by rw [h24, h14₁] at htest; omega
  obtain ⟨x, hx⟩ : ∃ x, nodes₁ = [x] := by
    have := hcorr₁.length; rw [h1] at this; exact List.length_eq_one_iff.mp this
  subst hx
  refine ⟨evs₁, x, by simpa using hext [] x (.root x), by simpa using hlog₁, ns₁, γ₁, hst₁, h1,
    hcorr₁, ?_⟩
  have := hLD₁ 0 (by omega)
  simpa [ndA] using this

end proofs

end

end Chazelle.Refinement
