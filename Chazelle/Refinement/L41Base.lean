module

public import Chazelle.Refinement.Hook
public import Chazelle.Refinement.Alg.L41
public import Chazelle.Core.Lemma41Exec
public import Chazelle.Refinement.HookDet

/-!
# Refinement of Lemma 4.1, part 1: tools

* `hookFreeB`: a decidable test for templates without marker (`NoHook.of_hookFreeB`);
* `Call.io`: the entry and exit of a call (what the decoding reads; shifts do not change it);
* `ExecH.whileLtN_io`: the loop rule of the observed semantics with a potential, an invariant on
  the calls so far, and a bound on the allocator (as `Exec.whileLtN_potential` and
  `L41.whileLtN_potential_lb'`);
* `NFAt.F_eq`: the chord family of a normal form is determined by the memory;
* `NodeD`: the submap held by a node of the merge tree (the decoding of its normal form);
* `ObsIO`, `LogDec`: the decoding of a merge call into an `Alg.MergeEv` (design §5, provisional
  until `Refinement/Obs.lean`);
* `MergeCallH`: the contract of the calls of the merge procedure (`MergePre`, a postcondition
  `Post` implying `MergePost`), as `MeetsH` of the marker; `mergeCallH_of` from `MergeMeets`.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Chazelle.Core.L41

@[expose] public section

/-! ## Templates without marker -/

/-- A decidable test for `NoHook`. -/
def hookFreeB : Stmt → Bool
  | .skip => true
  | .instr i => !isHook i
  | .seq s t => hookFreeB s && hookFreeB t
  | .ifLtN _ _ t e => hookFreeB t && hookFreeB e
  | .ifLtR _ _ t e => hookFreeB t && hookFreeB e
  | .whileLtN _ _ b => hookFreeB b
  | .whileLtR _ _ b => hookFreeB b

theorem NoHook.of_hookFreeB : ∀ {s : Stmt}, hookFreeB s = true → NoHook s
  | .skip, _ => .skip
  | .instr i, h => .instr (by simpa [hookFreeB] using h)
  | .seq s t, h => by
    simp only [hookFreeB, Bool.and_eq_true] at h
    exact .seq (of_hookFreeB h.1) (of_hookFreeB h.2)
  | .ifLtN _ _ t e, h => by
    simp only [hookFreeB, Bool.and_eq_true] at h
    exact .ifLtN (of_hookFreeB h.1) (of_hookFreeB h.2)
  | .ifLtR _ _ t e, h => by
    simp only [hookFreeB, Bool.and_eq_true] at h
    exact .ifLtR (of_hookFreeB h.1) (of_hookFreeB h.2)
  | .whileLtN _ _ b, h => .whileLtN (of_hookFreeB (s := b) h)
  | .whileLtR _ _ b, h => .whileLtR (of_hookFreeB (s := b) h)

/-! ## Calls as entry/exit pairs -/

/-- The entry and exit configurations of a call. -/
def Call.io (e : Call) : Config × Config := (e.c, e.c')

@[simp] theorem Call.io_shift (d : ℕ) (e : Call) : (e.shift d).io = e.io := rfl

@[simp] theorem Call.io_comp_shift (d : ℕ) : Call.io ∘ Call.shift d = Call.io := rfl

@[simp] theorem Call.io_map_shift (d : ℕ) (L : List Call) :
    (L.map (Call.shift d)).map Call.io = L.map Call.io := by
  simp [List.map_map, Function.comp_def]

/-! ## Loops -/

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- **The loop rule with logs**: an invariant `I c l` on the configuration and the calls `l` so
far, a potential `Φ`, and a quantity `ψ` (the allocator) growing by at most the cost. -/
theorem ExecH.whileLtN_io {a b : ℕ} {body : Stmt}
    (I : Config → List (Config × Config) → Prop) (Φ ψ : Config → ℕ)
    (hI : ∀ c l, I c l → WordsBounded W c)
    (hbody : ∀ c l, I c l → c.nreg a < c.nreg b →
      ∃ c' k L, ExecH P W R body c c' k L ∧ I c' (l ++ L.map Call.io) ∧ Φ c' + k + 2 ≤ Φ c ∧
        ψ c' ≤ ψ c + k)
    {c : Config} {l : List (Config × Config)} (hc : I c l) :
    ∃ c' k L, ExecH P W R (.whileLtN a b body) c c' k L ∧ I c' (l ++ L.map Call.io) ∧
      ¬ c'.nreg a < c'.nreg b ∧ k ≤ Φ c + 2 ∧ ψ c' ≤ ψ c + k := by
  induction hn : Φ c using Nat.strong_induction_on generalizing c l with
  | _ n ih =>
    by_cases ht : c.nreg a < c.nreg b
    · obtain ⟨c₁, k₁, L₁, hb, hI₁, hΦ, hψ⟩ := hbody c l hc ht
      obtain ⟨c', k₂, L₂, hl, hI', ht', hk₂, hψ'⟩ := ih (Φ c₁) (by omega) hI₁ rfl
      refine ⟨c', k₁ + 2 + k₂, _, .whileLtN_true ht hb hl, ?_, ht', by omega, by omega⟩
      simpa [List.map_append, List.append_assoc] using hI'
    · exact ⟨c, 2, [], .whileLtN_false ht (hI c l hc), by simpa using hc, ht, by omega,
        by omega⟩

/-- An observed run of a closed piece is a run, with empty log. -/
theorem ExecH.closedExec {s : Stmt} (hs : NoHook s) {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W R s c c' k L) : Exec P W s c c' k ∧ L = [] := by
  induction e with
  | skip hw => exact ⟨.skip hw, rfl⟩
  | instr _ hst he hw hw' => exact ⟨.instr hst he hw hw', rfl⟩
  | call _ _ _ => cases hs with | instr hi => simp [isHook, hookI, hookReg] at hi
  | seq _ _ ih₁ ih₂ =>
    cases hs with
    | seq h₁ h₂ =>
      obtain ⟨e₁, rfl⟩ := ih₁ h₁; obtain ⟨e₂, rfl⟩ := ih₂ h₂; exact ⟨.seq e₁ e₂, rfl⟩
  | ifLtN_true ht _ ih =>
    cases hs with
    | ifLtN h₁ _ => obtain ⟨e, rfl⟩ := ih h₁; exact ⟨.ifLtN_true ht e, rfl⟩
  | ifLtN_false ht _ ih =>
    cases hs with
    | ifLtN _ h₂ => obtain ⟨e, rfl⟩ := ih h₂; exact ⟨.ifLtN_false ht e, rfl⟩
  | ifLtR_true ht _ ih =>
    cases hs with
    | ifLtR h₁ _ => obtain ⟨e, rfl⟩ := ih h₁; exact ⟨.ifLtR_true ht e, rfl⟩
  | ifLtR_false ht _ ih =>
    cases hs with
    | ifLtR _ h₂ => obtain ⟨e, rfl⟩ := ih h₂; exact ⟨.ifLtR_false ht e, rfl⟩
  | whileLtN_false ht hw => exact ⟨.whileLtN_false ht hw, rfl⟩
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    cases hs with
    | whileLtN h₁ =>
      obtain ⟨e₁, rfl⟩ := ih₁ h₁; obtain ⟨e₂, rfl⟩ := ih₂ (.whileLtN h₁)
      exact ⟨.whileLtN_true ht e₁ e₂, rfl⟩
  | whileLtR_false ht hw => exact ⟨.whileLtR_false ht hw, rfl⟩
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    cases hs with
    | whileLtR h₁ =>
      obtain ⟨e₁, rfl⟩ := ih₁ h₁; obtain ⟨e₂, rfl⟩ := ih₂ (.whileLtR h₁)
      exact ⟨.whileLtR_true ht e₁ e₂, rfl⟩

/-- An observed run of the marker is one call. -/
theorem ExecH.hookCall {c c' : Config} {k : ℕ} {L : List Call} (e : ExecH P W R hook c c' k L) :
    R c c' k ∧ L = [⟨0, c, c', k⟩] := by
  cases e with
  | instr hi _ _ _ _ => exact absurd hi (by decide)
  | call hc _ _ => exact ⟨hc, rfl⟩

/-! ## Inversion of the observed semantics -/

theorem ExecH.seqInv {s t : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W R (.seq s t) c c' k L) :
    ∃ c₁ k₁ k₂ L₁ L₂, ExecH P W R s c c₁ k₁ L₁ ∧ ExecH P W R t c₁ c' k₂ L₂ ∧ k = k₁ + k₂ ∧
      L = L₁ ++ L₂.map (Call.shift k₁) := by
  cases e with
  | seq e₁ e₂ => exact ⟨_, _, _, _, _, e₁, e₂, rfl, rfl⟩

theorem ExecH.ifLtNInv {a b : ℕ} {t f : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W R (.ifLtN a b t f) c c' k L) :
    (c.nreg a < c.nreg b ∧ ∃ k₁ L₁, ExecH P W R t c c' k₁ L₁ ∧ k = k₁ + 1 ∧
      L = L₁.map (Call.shift 1)) ∨
    (¬ c.nreg a < c.nreg b ∧ ∃ k₁ L₁, ExecH P W R f c c' k₁ L₁ ∧ k = k₁ + 2 ∧
      L = L₁.map (Call.shift 1)) := by
  cases e with
  | ifLtN_true ht e₁ => exact Or.inl ⟨ht, _, _, e₁, rfl, rfl⟩
  | ifLtN_false ht e₁ => exact Or.inr ⟨ht, _, _, e₁, rfl, rfl⟩

theorem ExecH.whileLtNInv {a b : ℕ} {body : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W R (.whileLtN a b body) c c' k L) :
    (¬ c.nreg a < c.nreg b ∧ c' = c ∧ k = 2 ∧ L = []) ∨
    (c.nreg a < c.nreg b ∧ ∃ c₁ k₁ k₂ L₁ L₂, ExecH P W R body c c₁ k₁ L₁ ∧
      ExecH P W R (.whileLtN a b body) c₁ c' k₂ L₂ ∧ k = k₁ + 2 + k₂ ∧
      L = L₁.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2))) := by
  cases e with
  | whileLtN_false ht _ => exact Or.inl ⟨ht, rfl, rfl, rfl⟩
  | whileLtN_true ht e₁ e₂ => exact Or.inr ⟨ht, _, _, _, _, _, e₁, e₂, rfl, rfl⟩

/-- **The loop rule for logs**: an invariant `I c l` on the configuration and the calls `l` so
far, kept by every observed run of the body under the test, holds at the end of every observed
run of the loop. -/
theorem ExecH.whileLtN_log {a b : ℕ} {body : Stmt}
    (I : Config → List (Config × Config) → Prop)
    (hstep : ∀ c l c₁ k₁ L₁, I c l → c.nreg a < c.nreg b → ExecH P W R body c c₁ k₁ L₁ →
      I c₁ (l ++ L₁.map Call.io)) :
    ∀ (k : ℕ) {c c' : Config} {L : List Call} {l : List (Config × Config)},
      ExecH P W R (.whileLtN a b body) c c' k L → I c l →
        I c' (l ++ L.map Call.io) ∧ ¬ c'.nreg a < c'.nreg b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c c' L l e hI
    rcases e.whileLtNInv with ⟨ht, rfl, -, rfl⟩ | ⟨ht, c₁, k₁, k₂, L₁, L₂, e₁, e₂, hk, rfl⟩
    · exact ⟨by simpa using hI, ht⟩
    · have h₁ := hstep c l c₁ k₁ L₁ hI ht e₁
      obtain ⟨h₂, ht'⟩ := ih k₂ (by omega) e₂ h₁
      exact ⟨by simpa [List.map_append, List.append_assoc] using h₂, ht'⟩

/-- Back-linked cells (`m (e q + 2) = e (q - 1)`) with the same last cell are the same. -/
theorem links_eq {m : ℕ → ℕ} {e e' : ℕ → ℕ} {p : ℕ}
    (h : ∀ q, q < p → 1 ≤ q → m (e q + 2) = e (q - 1))
    (h' : ∀ q, q < p → 1 ≤ q → m (e' q + 2) = e' (q - 1)) (htop : e (p - 1) = e' (p - 1)) :
    ∀ q, q < p → e q = e' q := by
  intro q hq
  obtain ⟨d, hd⟩ : ∃ d, d = p - 1 - q := ⟨_, rfl⟩
  induction d generalizing q with
  | zero => rw [show q = p - 1 by omega]; exact htop
  | succ d ih =>
    have e1 := ih (q + 1) (by omega) (by omega)
    have a1 := h (q + 1) (by omega) (by omega)
    have a2 := h' (q + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at a1 a2
    rw [← a1, ← a2, e1]

/-! ## Decoding normal forms -/

/-- The chord records of a normal form are determined by the memory. -/
theorem _root_.Chazelle.Core.NFAt.chords_eq {m : ℕ → ℕ} {B : ℕ} {N N' : NF} (h : NFAt m B N) (h' : NFAt m B N') :
    N.chords = N'.chords := by
  have hl : N.chords.length = N'.chords.length := h.1.symm.trans h'.1
  apply List.ext_getElem hl
  intro i hi hi'
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.2.2.2.2.2.1 i hi
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'.2.2.2.2.2.1 i hi'
  have e1 : N.chord i = N.chords[i] := by unfold NF.chord; exact List.getD_eq_getElem _ _ hi
  have e2 : N'.chord i = N'.chords[i] := by unfold NF.chord; exact List.getD_eq_getElem _ _ hi'
  have hB3 : m (B + 3) = m (B + 3) := rfl
  rw [← e1, ← e2]
  rcases hc : N.chord i with ⟨x1, x2, x3, x4, x5⟩
  rcases hc' : N'.chord i with ⟨y1, y2, y3, y4, y5⟩
  rw [hc] at a1 a2 a3 a4 a5
  rw [hc'] at b1 b2 b3 b4 b5
  simp only at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  rw [← a1, ← a2, ← a3, ← a4, ← a5, b1, b2, b3, b4, b5]

/-- **The chord family of a normal form is determined by the memory.** -/
theorem _root_.Chazelle.Core.NFAt.F_eq {m : ℕ → ℕ} {B : ℕ} {N N' : NF} (h : NFAt m B N) (h' : NFAt m B N')
    (M : Model) (Q : Polygon) : N.F M Q = N'.F M Q := by
  unfold NF.F; rw [h.chords_eq h']

/-- **The submap of a node**: every normal form at `f` decodes, for the chain `v_s … v_{s+len}`
of `Q`, to `S`. -/
def NodeD (P : Polygon) (m : ℕ → ℕ) (f s len : ℕ) (S : Set (Set Point)) : Prop :=
  ∀ N, NFAt m f N → ∀ C : Chain, C.P = Qof P → C.s = s → C.m = len →
    N.F (chainModel C) (Qof P) = S

/-- A node decoding from one normal form at `f`. -/
theorem NodeD.of_nfAt {P : Polygon} {m : ℕ → ℕ} {f : ℕ} {C : Chain} {N : NF}
    (hN : NFAt m f N) (hC : C.P = Qof P) : NodeD P m f C.s C.m (N.F (chainModel C) (Qof P)) := by
  intro N' hN' C' h1 h2 h3
  have : C' = C := L41.chain_eq (by rw [h1, hC]) h2 h3
  subst this
  exact hN'.F_eq hN _ _

/-- A node survives writes above a bound below which its normal form is robust. -/
theorem NodeD.agree {P : Polygon} {m m' : ℕ → ℕ} {f s len A : ℕ} {S : Set (Set Point)}
    {N₀ : NF} (hN₀ : NFWithin m f A N₀) (h : NodeD P m f s len S)
    (he : ∀ a, a < A → m' a = m a) : NodeD P m' f s len S := by
  intro N hN C h1 h2 h3
  have e0 : NFAt m' f N₀ := hN₀ m' he
  rw [hN.F_eq e0]
  exact h N₀ hN₀.holds C h1 h2 h3

/-- The decoded submap from a node and a normal form at `f`. -/
theorem NodeD.F_eq {P : Polygon} {m : ℕ → ℕ} {f : ℕ} {C : Chain} {S : Set (Set Point)} {N : NF}
    (h : NodeD P m f C.s C.m S) (hN : NFAt m f N) (hC : C.P = Qof P) :
    N.F (chainModel C) (Qof P) = S := h N hN C hC rfl rfl

/-! ## Decoding a merge call -/

/-- **The decoding of a merge call** (entry `x.1`, exit `x.2`) into a merge event (design §5):
the junction descriptors (registers `0, 1, 2` of band `bMerge`), the input normal forms
(registers `3, 4`) decoded for the left and right chains, `γ₀, γ, D` (registers `5, 6, 7`), and
the output normal form (register `8` of the exit) decoded for the whole chain. -/
def ObsIO (P : Polygon) (x : Config × Config) (ev : Alg.MergeEv) : Prop :=
  (∃ Hs, JunctionAt x.1.nmem (rd x.1 bMerge 0) (rd x.1 bMerge 1) (rd x.1 bMerge 2) (Qof P) Hs
      ev.J) ∧
    (∃ N, NFAt x.1.nmem (rd x.1 bMerge 3) N ∧ N.F (chainModel ev.J.left) (Qof P) = ev.S₁) ∧
    (∃ N, NFAt x.1.nmem (rd x.1 bMerge 4) N ∧ N.F (chainModel ev.J.right) (Qof P) = ev.S₂) ∧
    rd x.1 bMerge 5 = ev.γ₀ ∧ rd x.1 bMerge 6 = ev.γ ∧ rd x.1 bMerge 7 = ev.D ∧
    (∃ N, NFAt x.2.nmem (rd x.2 bMerge 8) N ∧ N.F (chainModel ev.J.whole) (Qof P) = ev.S')

/-- **A log decodes** call by call into a list of merge events. -/
def LogDec (P : Polygon) (l : List (Config × Config)) (evs : List Alg.MergeEv) : Prop :=
  List.Forall₂ (ObsIO P) l evs

theorem LogDec.append {P : Polygon} {l l' : List (Config × Config)} {e e' : List Alg.MergeEv}
    (h : LogDec P l e) (h' : LogDec P l' e') : LogDec P (l ++ l') (e ++ e') :=
  List.rel_append h h'

/-! ## The contract of the merge calls -/

/-- **The merge call contract**: a call of the marker, under `MergePre`, satisfies `Post` with
the cost and frame of `MergeSpec`, and logs exactly itself. -/
def MergeCallH (R : Polygon → ℕ → Config → Config → ℕ → Prop) (κ F G H : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop) (Post : Polygon → Config → Config → Prop) : Prop :=
  MeetsH R hook (mergeBands ∪ oracleBands) (fun P W c => MergePre X Ok P W c) Post
    (fun _ c => mergeCost κ F G H c)
    (fun P W c c' L => ∃ k, L = [⟨0, c, c', k⟩] ∧ MergePre X Ok P W c ∧ Post P c c')

/-- The calls of a merge program meeting `MergeMeets`. -/
theorem mergeCallH_of {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (h : MergeMeets sM κ F G H X Ok) : MergeCallH (callsOf sM) κ F G H X Ok MergePost :=
  MeetsH.call h

end

end Chazelle.Refinement
