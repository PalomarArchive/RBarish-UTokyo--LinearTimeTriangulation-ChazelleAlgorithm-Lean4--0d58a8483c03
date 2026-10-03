module

public import Chazelle.Refinement.Alg.DownPiece

/-!
# The abstract model: the down phase, the merge of the pieces along `R*` (paper p. 519)

*"… merge them … into a normal-form … submap of `V(R*)`"* (p. 519).  As implemented, the pieces
of the host chain (`hostPieces`) are merged **sequentially** in chain order: the first piece
becomes the accumulated chain `⟨H.poly Q, 0, pos⟩` (granularity bound `γ₀`); every later piece is
merged into it (Lemma 3.5): junction `⟨H.poly Q, 0, pos, len⟩`, inputs the accumulated submap
and the piece's submap, bound `γ`, target `γ + 1` (one `fuseLoss`), degree cap `130`.  The
region's submap is the last accumulated submap (paper: merges two-by-two as in Lemma 4.1; see
`docs/hardening/refinement-design.md` §7).

The state of the accumulation is `none` (no piece yet) or `some (S, γ)` (the submap of the
accumulated chain and its granularity bound).
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-- **The merge of a piece `p` into the accumulated chain** `⟨H.poly Q, 0, p.s⟩` (submap `S`,
bound `γ`) as an event: junction `⟨H.poly Q, 0, p.s, p.len⟩`, inputs `S` and the piece's submap
`Sp`, bound `γ`, target `γ + 1`, degree cap `130`. -/
def IsAccMerge (Q : Polygon) (H : Host) (S Sp : Set (Set Point)) (p : Piece) (γ : ℕ)
    (e : MergeEv) : Prop :=
  e.J.P = H.poly Q ∧ e.J.s = 0 ∧ e.J.m₁ = p.s ∧ e.J.m₂ = p.len ∧ e.S₁ = S ∧ e.S₂ = Sp ∧
    e.γ₀ = γ ∧ e.γ = γ + 1 ∧ e.D = 130

/-- **One piece of the accumulation**: its submap is computed (`PieceRun`, merges `evp`); the
first piece becomes the accumulated chain (bound `γ₀`), a later one is merged into it (`Step`
says what a merge computes). -/
inductive PieceStep (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point))
    (H : Host) (γ₀ : ℕ) :
    Option (Set (Set Point) × ℕ) → Piece → List MergeEv → Option (Set (Set Point) × ℕ) → Prop
  /-- The first piece. -/
  | first {p : Piece} {evp : List MergeEv} {Sp : Set (Set Point)} :
      PieceRun Step Q T H γ₀ p evp Sp → PieceStep Step Q T H γ₀ none p evp (some (Sp, γ₀))
  /-- A later piece, merged by the event `e`. -/
  | merge {S : Set (Set Point)} {γ : ℕ} {p : Piece} {evp : List MergeEv} {Sp : Set (Set Point)}
      (e : MergeEv) : PieceRun Step Q T H γ₀ p evp Sp → IsAccMerge Q H S Sp p γ e → Step e →
      PieceStep Step Q T H γ₀ (some (S, γ)) p (evp ++ [e]) (some (e.S', γ + 1))

/-- **The accumulation along a list of pieces**, from a state to a state; `evs` is the sequence
of merges (piece by piece: the merges of its submap, then its merge into the accumulated
chain). -/
inductive AccSteps (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point))
    (H : Host) (γ₀ : ℕ) :
    Option (Set (Set Point) × ℕ) → List Piece → List MergeEv → Option (Set (Set Point) × ℕ) →
      Prop
  /-- No piece. -/
  | nil (a : Option (Set (Set Point) × ℕ)) : AccSteps Step Q T H γ₀ a [] [] a
  /-- One piece, then the rest. -/
  | cons {a a' a'' : Option (Set (Set Point) × ℕ)} {p : Piece} {ps : List Piece}
      {e e' : List MergeEv} : PieceStep Step Q T H γ₀ a p e a' →
      AccSteps Step Q T H γ₀ a' ps e' a'' → AccSteps Step Q T H γ₀ a (p :: ps) (e ++ e') a''

/-- **The region's submap** (p. 519): for the host `H` at merge grade `μ` with piece target
`γ₀`, the accumulation along all the pieces `hostPieces Q.n μ H` from no piece yields the
submap `SR` of the host chain; `evs` is the sequence of merges. -/
def RegionRun (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (μ γ₀ : ℕ)
    (H : Host) (evs : List MergeEv) (SR : Set (Set Point)) : Prop :=
  ∃ γR, AccSteps Step Q T H γ₀ none (hostPieces Q.n μ H) evs (some (SR, γR))

/-- The accumulation composes along lists of pieces. -/
theorem AccSteps.append {Step : MergeEv → Prop} {Q : Polygon} {T : ℕ → ℕ → Set (Set Point)}
    {H : Host} {γ₀ : ℕ} {a a' a'' : Option (Set (Set Point) × ℕ)} {ps qs : List Piece}
    {e e' : List MergeEv} (h : AccSteps Step Q T H γ₀ a ps e a')
    (h' : AccSteps Step Q T H γ₀ a' qs e' a'') : AccSteps Step Q T H γ₀ a (ps ++ qs) (e ++ e') a'' := by
  induction h with
  | nil => simpa using h'
  | cons hp _ ih => simpa [List.append_assoc] using AccSteps.cons hp (ih h')

/-- One piece as an accumulation. -/
theorem AccSteps.single {Step : MergeEv → Prop} {Q : Polygon} {T : ℕ → ℕ → Set (Set Point)}
    {H : Host} {γ₀ : ℕ} {a a' : Option (Set (Set Point) × ℕ)} {p : Piece} {e : List MergeEv}
    (h : PieceStep Step Q T H γ₀ a p e a') : AccSteps Step Q T H γ₀ a [p] e a' := by
  simpa using AccSteps.cons h (AccSteps.nil a')

end

end Chazelle.Refinement.Alg
