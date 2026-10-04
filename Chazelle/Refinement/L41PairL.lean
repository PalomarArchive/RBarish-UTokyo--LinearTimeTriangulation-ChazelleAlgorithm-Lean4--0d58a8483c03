module

public import Chazelle.Refinement.L41Pair
public import Chazelle.Refinement.L41Alg

/-!
# Refinement of Lemma 4.1, part 4: the pair loop of a level

* `LevelD`: the submaps of the nodes of a level array (the model's level `l`);
* `CellD`: the submaps of the cells written by the pair loop so far (for every back-linked
  choice of the cells, `links_eq`);
* `pairL_log`: under the hypotheses of `L41.pairL_exec`, every observed run of `pairL hook`
  logs the merges of the first `⌊j/2⌋` pairs of the level, in order: the log decodes into the
  events of `Alg.PairLevel` on the first `2 ⌊j/2⌋` nodes, and the cells hold the merged nodes.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge
  Finset

@[expose] public section

/-- **The submaps of a level array** at `B` (shapes `ns`, model nodes `l`). -/
def LevelD (P : Polygon) (m : ℕ → ℕ) (B : ℕ) (ns : List Shp) (l : List Alg.Node) : Prop :=
  ∀ k, k < ns.length → NodeD P m (m (B + 2 * k + 1)) (nd ns k).1 (nd ns k).2.1 (ndA l k).S

/-- **The submaps of the cells** of the first `p` merged pairs (last cell `top`), for every
back-linked choice `e` of the cells. -/
def CellD (P : Polygon) (m : ℕ → ℕ) (top : ℕ) (ns : List Shp) (outs : List Alg.Node) (p : ℕ) :
    Prop :=
  ∀ e : ℕ → ℕ, (∀ q, q < p → 1 ≤ q → m (e q + 2) = e (q - 1)) → (1 ≤ p → top = e (p - 1)) →
    ∀ q, q < p → NodeD P m (m (e q + 1)) (nd ns (2 * q)).1
      ((nd ns (2 * q)).2.1 + (nd ns (2 * q + 1)).2.1) (ndA outs q).S

theorem CellD.of_e {P : Polygon} {m : ℕ → ℕ} {top : ℕ} {ns : List Shp} {outs : List Alg.Node}
    {p : ℕ} (e₀ : ℕ → ℕ) (hl : ∀ q, q < p → 1 ≤ q → m (e₀ q + 2) = e₀ (q - 1))
    (ht : 1 ≤ p → top = e₀ (p - 1))
    (hD : ∀ q, q < p → NodeD P m (m (e₀ q + 1)) (nd ns (2 * q)).1
      ((nd ns (2 * q)).2.1 + (nd ns (2 * q + 1)).2.1) (ndA outs q).S) :
    CellD P m top ns outs p := by
  intro e hl' ht' q hq
  have := links_eq hl hl' (by rw [← ht (by omega), ht' (by omega)]) q hq
  rw [← this]; exact hD q hq

theorem ndA_append_lt {l l' : List Alg.Node} {q : ℕ} (h : q < l.length) :
    ndA (l ++ l') q = ndA l q := by
  unfold ndA; rw [List.getD_append _ _ _ _ h]

theorem ndA_append_len {l : List Alg.Node} {x : Alg.Node} : ndA (l ++ [x]) l.length = x := by
  unfold ndA; simp

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 32000000 in
/-- **The pair loop of a level, observed.** -/
theorem pairL_log (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = Qof P → Ok P (chainModel C))
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ c₀ c₁ k₀ ev, MergePre X Ok P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev)
    {c0 : Config} {A0 B hp hX γ₀ tgt : ℕ} {ns : List Shp} {nodes : List Alg.Node}
    (hj : 1 ≤ ns.length)
    (hA : c0.nreg ALLOC = A0) (h62 : c0.nreg 160062 = 0) (h65 : c0.nreg 160065 = B)
    (h64 : c0.nreg 160064 = 0) (h67 : c0.nreg 160067 = ns.length - 1)
    (h33 : c0.nreg 160033 = γ₀) (h34 : c0.nreg 160034 = tgt) (h00 : c0.nreg 160000 = hX)
    (h24 : c0.nreg 160024 = 1) (h80 : c0.nreg 160080 = 2) (h81 : c0.nreg 160081 = 5)
    (h83 : c0.nreg 160083 = 3) (h84 : c0.nreg 160084 = 4)
    (hL : LevelAt P c0.nmem A0 B hp ns) (hc : Consec ns) (hB : B + 2 * ns.length ≤ A0)
    (hγ : ∀ k, k < ns.length → (nd ns k).2.2 ≤ γ₀)
    (hγ1 : ∀ k, k < ns.length → 1 ≤ (nd ns k).2.2)
    (hXh : X.holds P c0.nmem hX A0) (hcap : γ₀ + fuseLoss ≤ X.cap P c0.nmem hX)
    (htg : γ₀ + fuseLoss ≤ tgt)
    (hbud : A0 + ∑ q ∈ range (ns.length / 2), (pairCost κ F G H ns γ₀ q + 8) ≤ W)
    (hcorr : Corr nodes ns) (hLD : LevelD P c0.nmem B ns nodes)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (pairL hook) c0 c' k L) :
    PairSt P W X c0 A0 B hp hX tgt ns (pairCost κ F G H ns γ₀) (ns.length / 2) c' ∧
      ∃ evs outs, Alg.PairLevel (Step P) (Qof P) γ₀ tgt (nodes.take (2 * (ns.length / 2)))
          evs outs ∧ LogDec P (L.map Call.io) evs ∧ outs.length = ns.length / 2 ∧
        CellD P c'.nmem (c'.nreg 160063) ns outs (ns.length / 2) := by
  have hAl : ALLOC = 9999 := rfl
  set j := ns.length with hjdef
  set pcs := pairCost κ F G H ns γ₀ with hpcs
  have hsum_mono : ∀ p, p ≤ j / 2 → ∑ q ∈ range p, (pcs q + 8) ≤
      ∑ q ∈ range (j / 2), (pcs q + 8) := fun p hp =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hp)
  have hlenN : nodes.length = j := hcorr.length
  -- the invariant
  let I : Config → List (Config × Config) → Prop := fun c l =>
    ∃ p evs outs, p ≤ j / 2 ∧ PairSt P W X c0 A0 B hp hX tgt ns pcs p c ∧
      Alg.PairLevel (Step P) (Qof P) γ₀ tgt (nodes.take (2 * p)) evs outs ∧ LogDec P l evs ∧
      outs.length = p ∧ CellD P c.nmem (c.nreg 160063) ns outs p
  have hI0 : I c0 [] := ⟨0, [], [], Nat.zero_le _,
    ⟨e.wb_left, by rw [h62], by rw [h65]; ring, h64, by omega, by rw [hA]; simp,
      fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      by rw [hA]; exact hXh, rfl, fun _ => 0, fun q hq => by omega, fun h => by omega⟩,
    by simpa using Alg.PairLevel.nil, List.Forall₂.nil, rfl, fun _ _ _ q hq => by omega⟩
  -- one pair
  have hstep : ∀ c l c₁ k₁ L₁, I c l → c.nreg 160062 < c.nreg 160067 →
      ExecH P W (Exec P W sM) (pairS hook) c c₁ k₁ L₁ → I c₁ (l ++ L₁.map Call.io) := by
    rintro c l c₁ k₁ L₁ ⟨p, evs, outs, hpj, hstc, hPL, hLDl, hlo, hCD⟩ htest e₁
    obtain ⟨hwc, c62, c65, c64, cA0, cA1, cm, crm, co, cr, crr, cX, ccap, ee, hee, hprev⟩ := hstc
    have c67 : c.nreg 160067 = j - 1 := by
      rw [cr _ (bandOK_l41 (by omega) (by omega)) (not_pairRG (by omega)) (by rw [hAl]; omega)]
      exact h67
    rw [c62, c67] at htest
    have cr' : ∀ r, 160000 ≤ r → r < 160035 → c.nreg r = c0.nreg r := fun r a b =>
      cr r (bandOK_l41 a (by omega)) (not_pairRG (by omega)) (by rw [hAl]; omega)
    have cr'' : ∀ r, 160065 < r → r < 160090 → c.nreg r = c0.nreg r := fun r a b =>
      cr r (bandOK_l41 (by omega) (by omega)) (not_pairRG (by omega)) (by rw [hAl]; omega)
    set A := c.nreg ALLOC with hAdef
    have hp1 : 2 * p + 1 < j := by omega
    have hpj' : p < j / 2 := by omega
    obtain ⟨C1, s1, m1', n1⟩ := hL (2 * p) (by omega)
    obtain ⟨C2, s2, m2', n2⟩ := hL (2 * p + 1) hp1
    have cmA : ∀ a, a < A0 → c.nmem a = c0.nmem a := cm
    have n1c := (n1.agree cmA).mono cA0
    have n2c := (n2.agree cmA).mono cA0
    have hcons : C2.s = C1.s + C1.m := by rw [s1, s2, m1', hc (2 * p) hp1]
    have kb1 : c.nmem (c0.nmem (B + 2 * (2 * p) + 1)) ≤ kb (nd ns (2 * p)) :=
      n1c.chords_kb hG m1' (hγ1 _ (by omega))
    have kb2 : c.nmem (c0.nmem (B + 2 * (2 * p + 1) + 1)) ≤ kb (nd ns (2 * p + 1)) :=
      n2c.chords_kb hG m2' (hγ1 _ hp1)
    have hbp : A + 5 + pcs p + 3 ≤ W := by
      have := hsum_mono (p + 1) (by omega)
      rw [Finset.sum_range_succ] at this
      omega
    have hmc : mergeCostV κ F G H (c.nmem (c0.nmem (B + 2 * (2 * p) + 1)))
        (c.nmem (c0.nmem (B + 2 * (2 * p + 1) + 1))) γ₀ (C1.m + C2.m) ≤ pcs p := by
      have := mergeCostV_mono κ F G H γ₀ (C1.m + C2.m) kb1 kb2
      rw [m1', m2'] at this ⊢; exact this
    -- the run of the body is the run of `pairS_exec`
    obtain ⟨c'', k'', e'', hk'', hw'', hAk'', E, TD, f, C, hE1, hE2, hA'', w0, w1, w2, hCs, hCm,
        hN, q63, q65, q62, q64, mem'', rmem'', out'', hX'', cap'', fr'', frr''⟩ :=
      pairS_exec hG hWh hWn hMM hXc hOk hwc (A := A) (ptr := B + 4 * p)
        (d1 := c0.nmem (B + 2 * (2 * p))) (f1 := c0.nmem (B + 2 * (2 * p) + 1))
        (d2 := c0.nmem (B + 2 * (2 * p + 1))) (f2 := c0.nmem (B + 2 * (2 * p + 1) + 1))
        (prev := c.nreg 160063) (i := 2 * p) (j := p) (hX := hX) (γ₀ := γ₀) (tgt := tgt)
        rfl c65 rfl c62 c64 (by rw [cr' _ (by omega) (by omega)]; exact h33)
        (by rw [cr' _ (by omega) (by omega)]; exact h34)
        (by rw [cr' _ (by omega) (by omega)]; exact h00)
        (by rw [cr' _ (by omega) (by omega)]; exact h24)
        (by rw [cr'' _ (by omega) (by omega)]; exact h80)
        (by rw [cr'' _ (by omega) (by omega)]; exact h81)
        (by rw [cr'' _ (by omega) (by omega)]; exact h83)
        (by rw [cr'' _ (by omega) (by omega)]; exact h84)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        n1c n2c (by rw [← s1] at *; exact hγ _ (by omega)) (hγ _ hp1) hcons cX
        (by rw [ccap]; exact hcap) htg (by omega) (by omega) (by omega) (by omega)
    have e₁' : Exec P W (pairS sM) c c₁ k₁ := by rw [← pairS_hook_fill]; exact e₁.erase
    obtain ⟨rfl, rfl⟩ := e₁'.det e''
    -- the submaps of the two nodes, at `c`
    have hD1 : NodeD P c.nmem (c0.nmem (B + 2 * (2 * p) + 1)) C1.s C1.m (ndA nodes (2 * p)).S := by
      have := hLD (2 * p) (by omega)
      rw [← s1, ← m1'] at this
      obtain ⟨-, -, -, -, -, -, N0, hN0, -⟩ := n1
      exact NodeD.agree hN0 this cmA
    have hD2 : NodeD P c.nmem (c0.nmem (B + 2 * (2 * p + 1) + 1)) C2.s C2.m
        (ndA nodes (2 * p + 1)).S := by
      have := hLD (2 * p + 1) hp1
      rw [← s2, ← m2'] at this
      obtain ⟨-, -, -, -, -, -, N0, hN0, -⟩ := n2
      exact NodeD.agree hN0 this cmA
    obtain ⟨hs1, hm1⟩ := hcorr.get (k := 2 * p) (by omega)
    obtain ⟨hs2, hm2⟩ := hcorr.get (k := 2 * p + 1) hp1
    obtain ⟨ev, hlog, hstep, hmerge, hnew⟩ :=
      pairS_log hG hWh hWn hMM hXc hOk hStep hwc (A := A) (ptr := B + 4 * p)
        (d1 := c0.nmem (B + 2 * (2 * p))) (f1 := c0.nmem (B + 2 * (2 * p) + 1))
        (d2 := c0.nmem (B + 2 * (2 * p + 1))) (f2 := c0.nmem (B + 2 * (2 * p + 1) + 1))
        (prev := c.nreg 160063) (i := 2 * p) (j := p) (hX := hX) (γ₀ := γ₀) (tgt := tgt)
        (x := ndA nodes (2 * p)) (y := ndA nodes (2 * p + 1))
        rfl c65 rfl c62 c64 (by rw [cr' _ (by omega) (by omega)]; exact h33)
        (by rw [cr' _ (by omega) (by omega)]; exact h34)
        (by rw [cr' _ (by omega) (by omega)]; exact h00)
        (by rw [cr' _ (by omega) (by omega)]; exact h24)
        (by rw [cr'' _ (by omega) (by omega)]; exact h80)
        (by rw [cr'' _ (by omega) (by omega)]; exact h81)
        (by rw [cr'' _ (by omega) (by omega)]; exact h83)
        (by rw [cr'' _ (by omega) (by omega)]; exact h84)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        (by rw [cmA _ (by omega)]; congr 1; omega)
        n1c n2c (by rw [hs1, s1]) (by rw [hm1, m1']) (by rw [hm2, m2']) hD1 hD2
        (by rw [← s1] at *; exact hγ _ (by omega)) (hγ _ hp1) hcons cX
        (by rw [ccap]; exact hcap) htg (by omega) (by omega) (by omega) (by omega) e₁
    -- the new cells
    set enew : ℕ → ℕ := fun q => if q = p then E else ee q with henew
    have hlinks : ∀ q, q < p + 1 → 1 ≤ q → c₁.nmem (enew q + 2) = enew (q - 1) := by
      intro q hq hq1
      rcases Nat.lt_or_ge q p with hqp | hqp
      · obtain ⟨a1, a2, a3, -⟩ := hee q hqp
        simp only [henew, show q ≠ p by omega, show q - 1 ≠ p by omega, ite_false]
        rw [mem'' _ (by omega)]; exact a3 hq1
      · have hqe : q = p := by omega
        subst hqe
        simp only [henew, ite_true, show q - 1 ≠ q by omega, ite_false]
        rw [w2, hprev hq1]
    refine ⟨p + 1, evs ++ [ev], outs ++ [⟨(ndA nodes (2 * p)).s,
        (ndA nodes (2 * p)).m + (ndA nodes (2 * p + 1)).m, ev.S'⟩], by omega, ?_, ?_,
      hLDl.append (by simpa using hlog), by simp [hlo], ?_⟩
    · -- the state of the pair loop
      refine ⟨hw'', by rw [q62]; ring, by rw [q65]; ring, q64, by omega, ?_,
        fun a ha => by rw [mem'' a (by omega)]; exact cm a ha,
        fun a ha => by rw [rmem'' a (by omega)]; exact crm a ha, by rw [out'']; exact co,
        fun r h1 h2 h3 => by rw [fr'' r h1 h2 h3]; exact cr r h1 h2 h3,
        fun r h1 h2 => by rw [frr'' r h1 h2]; exact crr r h1 h2,
        by rw [hA'']; exact hX'', by rw [cap'']; exact ccap,
        enew, fun q hq => ?_, fun _ => by simp [henew, q63]⟩
      · rw [hA'', Finset.sum_range_succ]; omega
      · rcases Nat.lt_or_ge q p with hqp | hqp
        · obtain ⟨a1, a2, a3, C', b1, b2, b3⟩ := hee q hqp
          simp only [henew, show q ≠ p by omega, ite_false]
          refine ⟨a1, by omega, fun hq1 => ?_, C', b1, b2, ?_⟩
          · have := hlinks q (by omega) hq1
            simpa [henew, show q ≠ p by omega] using this
          rw [mem'' _ (by omega), mem'' _ (by omega), hA'']
          exact (b3.agree mem'').mono (by omega)
        · have hqe : q = p := by omega
          subst hqe
          simp only [henew, ite_true]
          refine ⟨by omega, by omega, fun hq1 => ?_, C, ?_, ?_, ?_⟩
          · have := hlinks q (by omega) hq1
            simpa [henew] using this
          · rw [hCs, s1]
          · rw [hCm, m1', m2']
          · rw [w0, w1, hA'']; exact hN
    · -- the model's level so far
      rw [take_two_succ nodes p ⟨0, 0, ∅⟩ (by omega)]
      exact hPL.append (by simp; omega) (Alg.PairLevel.one hmerge hstep)
    · -- the cells
      refine CellD.of_e enew hlinks (fun _ => by simp [henew, q63]) fun q hq => ?_
      rcases Nat.lt_or_ge q p with hqp | hqp
      · obtain ⟨a1, a2, -, C', -, -, b3⟩ := hee q hqp
        obtain ⟨-, -, -, -, -, -, N0, hN0, -⟩ := b3
        have hold := hCD ee (fun q hq h1 => (hee q hq).2.2.1 h1) (fun h => hprev h) q hqp
        simp only [henew, show q ≠ p by omega, ite_false]
        rw [mem'' _ (by omega), ndA_append_lt (by omega)]
        exact NodeD.agree hN0 hold mem''
      · have hqe : q = p := by omega
        subst hqe
        simp only [henew, ite_true]
        rw [← hlo, ndA_append_len]
        rw [q63] at hnew
        have e1 : (nd ns (2 * outs.length)).1 = C1.s := by rw [hlo, s1]
        have e2 : (nd ns (2 * outs.length)).2.1 + (nd ns (2 * outs.length + 1)).2.1 =
            C1.m + C2.m := by rw [hlo, m1', m2']
        rw [e1, e2]; exact hnew

  obtain ⟨⟨p, evs, outs, hpj, hst, hPL, hLD', hlo, hCD⟩, htest⟩ :=
    ExecH.whileLtN_log (P := P) (W := W) (R := Exec P W sM) (a := 160062) (b := 160067)
      (body := pairS hook) I hstep k e hI0
  -- the end of the loop
  have c67 : c'.nreg 160067 = j - 1 := by
    rw [hst.2.2.2.2.2.2.2.2.2.1 _ (bandOK_l41 (by omega) (by omega)) (not_pairRG (by omega))
      (by rw [hAl]; omega)]; exact h67
  have hpe : p = j / 2 := by rw [hst.2.1, c67] at htest; omega
  subst hpe
  exact ⟨hst, evs, outs, hPL, by simpa using hLD', hlo, hCD⟩

end proofs

end

end Chazelle.Refinement
