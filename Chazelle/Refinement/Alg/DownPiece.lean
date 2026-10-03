module

public import Chazelle.Refinement.Alg.Up
public import Chazelle.Refinement.Alg.Merge
public import Chazelle.Core.DownPhaseDrvRPc
public import Chazelle.Core.DownPhaseBoxChain

/-!
# The abstract model: the down phase, pieces of a host (paper §4.2, Lemma 4.2, pp. 518–520)

Lemma 4.2's step (p. 519): *"for each region `R` of `S` … the arcs of `R` partition into a
constant number of single edges and vertex-to-vertex pieces of `∂C` with at most `2^{⌈βλ⌉}`
edges; Lemma 4.1 gives a canonical submap for each piece …; merge them … into a … submap of
`V(R*)`"*, where `R*` is the boundary of `R` minus one edge, a polygonal curve.

The curve `R*` is described by a **host** `H` (`Core.Host`: runs of consecutive vertices of `Q`
and single points on edges of `Q`); its chain is `C_R = ⟨H.poly Q, 0, #pts − 1⟩`.  This file
fixes the pieces of `C_R` and what is computed for each piece, as implemented (deviations in
`docs/hardening/refinement-design.md` §7):

* `hostPieces n μ H`: the **pieces** of `C_R` in chain order.  The **leaves** are the chunks of
  at most `2^μ` edges of the run interiors (`DrvR.hostLeaves`: a leaf avoids the first and the
  last point of its run, the padding rule M2, and the wrap-around edge `v_{n-1} v_0`); the
  **connectors** are the non-empty gaps between consecutive leaves (and before the first, after
  the last).  A leaf `(s, len, a)` is the host sub-chain from host point `s` with `len` edges,
  which is the chain `v_a … v_{a+len}` of `Q` (a *twin* chain).
* `LeafSrc`: the submap of the `Q`-chain of a leaf: brute force (`len < 65`: any canonical
  submap of granularity `1` or `2`, cap `4`) or **Lemma 4.1** (`L41Run`, grade `⌈log₂ len⌉`, from
  the table `T` of the up phase).
* `boxT C C' S`: the **box transport** of a submap of the `Q`-chain `C` to its twin `C'` in the
  host polygon: the chords of `S` that do not span the whole box of `C` (finding M6), stretched
  by the box map `BoxT.phi C C'`.
* `PieceRun`: a connector gets the empty submap; a leaf gets a `γ₀`-canonical (cap `4`)
  submap obtained from the box transport of its `LeafSrc` submap by contraction (granularity
  enforcement, §3.3: successive removals of removable chords, `Contracts`).
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-! ## The pieces of a host chain -/

/-- **A piece** of the host chain `C_R`: a connector (host start `s`, `len` edges) or a leaf
(host start `s`, `len` edges, which are the edges of `v_a … v_{a+len}` of `Q`). -/
inductive Piece where
  /-- A connector: the host sub-chain from point `s` with `len` edges. -/
  | conn (s len : ℕ)
  /-- A leaf: the host sub-chain from point `s` with `len` edges, twin of `v_a … v_{a+len}`. -/
  | leaf (s len a : ℕ)

/-- The host start of a piece. -/
def Piece.s : Piece → ℕ
  | .conn s _ => s
  | .leaf s _ _ => s

/-- The number of edges of a piece. -/
def Piece.len : Piece → ℕ
  | .conn _ len => len
  | .leaf _ len _ => len

/-- The pieces from position `pos` on, for the remaining leaves `xs` (triples `(s, len, a)`) of a
host with `NP` points: before each leaf the connector `[pos, s]` if it is non-empty; after the
last leaf the connector to the last point `NP − 1` if it is non-empty. -/
def piecesFrom (NP : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → List Piece
  | [], pos => if pos < NP - 1 then [.conn pos (NP - 1 - pos)] else []
  | x :: xs, pos =>
    (if pos < x.1 then [.conn pos (x.1 - pos)] else []) ++
      .leaf x.1 x.2.1 x.2.2 :: piecesFrom NP xs (x.1 + x.2.1)

/-- **The pieces of the host chain** of `H` at merge grade `μ` (`n` the number of vertices of
`Q`): the leaves are the chunks of at most `2^μ` edges of the run interiors
(`DrvR.hostLeaves`), with the connectors between them. -/
def hostPieces (n μ : ℕ) (H : Host) : List Piece :=
  piecesFrom (H.pts n).length (DrvR.hostLeaves n (2 ^ μ) 0 H) 0

/-! ## The box transport -/

/-- A chord of the box of `C` that spans the whole box (both ends on the side walls). -/
def WallChord (C : Chain) (c : Set Point) : Prop :=
  ∃ y, c = Visibility.hseg y (-C.radius) C.radius

/-- **The box transport** of a submap `S` of `C` to the twin chain `C'` (B3′, finding M6): the
chords of `S` not spanning the box, stretched by the box map `BoxT.phi C C'`. -/
noncomputable def boxT (C C' : Chain) (S : Set (Set Point)) : Set (Set Point) :=
  {d | ∃ c ∈ S, ¬ WallChord C c ∧ d = BoxT.phi C C' '' c}

/-! ## The submaps of the pieces -/

/-- **The submap of the `Q`-chain `v_a … v_{a+len}` of a leaf** and the merges it takes: brute
force below `65` edges (granularity `1` for one edge, else `2`; cap `4`; no merge), else Lemma 4.1
at grade `⌈log₂ len⌉` from the table `T`. -/
noncomputable def LeafSrc (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point))
    (a len : ℕ) (evs : List MergeEv) (S₀ : Set (Set Point)) : Prop :=
  if len < 65 then evs = [] ∧ ChainCanonical Q a len S₀ (if len = 1 then 1 else 2) 4
  else L41Run Step Q T (Nat.clog 2 len) a len evs S₀

/-- **The submap `Sp` of a piece** of the host chain of `H` and the merges `evs` it takes: the
empty submap for a connector; for a leaf, a `γ₀`-canonical (cap `4`) submap obtained by
contraction (`Contracts`, granularity enforcement §3.3) from the box
transport of its `LeafSrc` submap to the host sub-chain. -/
def PieceRun (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (H : Host)
    (γ₀ : ℕ) : Piece → List MergeEv → Set (Set Point) → Prop
  | .conn _ _, evs, Sp => evs = [] ∧ Sp = ∅
  | .leaf s len a, evs, Sp => ∃ S₀, LeafSrc Step Q T a len evs S₀ ∧
      ∃ C C' : Chain, C.P = Q ∧ C.s = a ∧ C.m = len ∧ C'.P = H.poly Q ∧ C'.s = s ∧ C'.m = len ∧
        Contracts (chainModel C') γ₀ (boxT C C' S₀) Sp ∧ Canonical (chainModel C') Q Sp γ₀ 4

end

end Chazelle.Refinement.Alg
