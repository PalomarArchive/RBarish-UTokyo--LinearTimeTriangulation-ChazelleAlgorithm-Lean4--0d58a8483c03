# The Lemma 3.2 search (`FindOK` / `Restore.FindSpec`): design notes

Status: design record of the search, kept during implementation (the Lean files
`Chazelle/Core/RestoreSearch*.lean` are the reference). `TestOK` is proved (`Restore.testOK`).

## What a successful test means

For a region `R` of `S = N.F` with arcs `A_1 … A_k` (cyclic, alternating with exit chords), a
test at a candidate `x` in direction `σ` succeeds iff the ray from `x` starts in `R`, first leaves
the domain at `x'`, and the chord `xx'` passes `CountOK` (two exit chords of `R` attached
strictly on each side). For `x` strictly inside `A_i` and `x'` strictly inside `A_j`, `CountOK`
holds iff `A_i`, `A_j` are not adjacent and distinct (between two arcs there is one exit chord, so
each side needs an arc strictly between them). So for a non-adjacent pair `(i, j)` the search
looks for a point of `A_i` whose chord lands in `A_j` (the paper's Lemma 3.2, "a point of `A_1`
that sees `A_2`").

## Existence (completeness of `FindOK`)

`RestoreMath.exists_step` (Lemma 3.3 for good models): if `FullDegLe D` and `R` has more than `D`
exit chords, a chord of the full augmented map splits `R` well. It is attached at a walk vertex
`X` (its defining vertex) in some closed arc `A_i`, and its far end `X'` lies in some closed arc
`A_j`. `TestOK` completeness: the test at `X` in the direction of the chord is valid and hits, and
succeeds since the chord splits `R` well (`counts_of_splitsWell`).

## The descent (paper, p. 509–510)

Cut `A_i` with the cutter: pieces `α`. Test every piece end (walk vertices). For a kind-1 piece
`α` (chain `Cα`, canonical normal form `N_α` with tree decomposition, `PieceWalk` agreement), the
good vertex `X` (if it lies in `α`) faces a leaf region of `N_α`; descend from the root: at the
node of chord `k = ab` of `N_α`, test the points `a`, `b` (the M-positions agreeing with the
attachments of `k`, when they lie in the piece) in the direction of `k`; on success stop; else the
shots give `aa'`, `bb'` in `M`, and the pruning lemma (`RestorePrune.prune`) puts `X` strictly on
the side of `aa'` (and of `bb'`) that contains `A_j`. The paper (Lemma 2.4, "B_j coincides with
one of α ∩ α₁ or α ∩ α₂") concludes that `X` is on a determined side of `k` in `Cα`'s walk, so it
faces a region of one child (`RestoreTree.decide_side`). At a leaf, test all walk vertices of the
leaf region (`O(γ')` with `γ' ≤ H γ`).

## The missing link (to design and prove)

Translate "strictly on the side of `aa'` containing `A_j`" (keys of `M`) into "on the low/high
side of `k`" (keys of `chainModel Cα`, restricted to the stretch of the piece). Subtleties:

1. `b` may be attached on the side of `Cα` that the piece does not traverse (the segment `ab`
   leaves `a` on the piece side and may reach `b` from the other side), or on the box/slit of
   `Cα`'s model; then `b` has no M-position in the piece.
2. `a'` may come before `b` on the segment (the ray in `M` is blocked by walk points outside
   `Cα`); then `a' ∉ Cα` and `aa' ⊊ ab`.
3. Two stretches (`PieceWalk` second case): sides of `k` within the piece may be split.

Plan: state the link as a key-order lemma on `M`'s walk circle plus the `Agree` correspondence,
proved from the non-crossing of `aa'`, `bb'` (both on the line of `k`), `same_side`, and the
cyclic order of the piece. If the general link is too hard, restrict the descent to node chords
with both attachments in the piece's stretch and handle the others by testing the whole region
(cost bound to be checked: canonical `N_α` regions have ≤ 4 chords).

## Resolution plan: cut points instead of Lemma 2.4

Let `P = [s, e]` be the piece as a key interval of `M` (`PieceWalk`: walk vertices `s … s + m`).
For the node chord `k` of `N_α` with attachments `a_α`, `b_α` in `Cα`'s walk, let `a_M`, `b_M` be
the agreeing positions of `M` **when they lie in the stretch of `P`**. Then the two sides of `k`
(cyclic key intervals of `Cα`'s walk) cut `P` at the existing cut points:

* both in `P` (`a_M` before `b_M`): `(a_M, b_M)` is one side, `[s, a_M) ∪ (b_M, e]` the other;
* one in `P`: `[s, a_M)` and `(a_M, e]` are on different sides;
* none: `P` lies on one side (descend without testing).

So the descent only has to decide whether the good vertex `X` is before or after a cut point
(within `P`). Test at `a_M` in the direction of `k`:

* (M1) **valid and hits**: `k` attached at `a_α` ⇒ the direction enters the left sector of `Cα`'s
  walk at `a_α`, hence of `M`'s walk at `a_M` (`Agree.sideLeft_eq`, not at the first vertex of a
  stretch); if `a_M` is strictly inside `A_i`, `FIn` holds (`ValidB`); a valid ray leaves the
  bounded domain, so the shot hits (`noHit_false`).
* success ⇒ done; failure ⇒ chord `aa'` failing `CountOK`; `prune` ⇒ `X` strictly on the side of
  `aa'` containing `A_j`.
* (M2) **if `a'` lies in `P` then `a' = b` as points** (the open part of `k` avoids `Cα`, `M`'s ray
  stops at the first point of `Cα`, and box points of `Cα`'s model are not chain points) and the
  arrival position of `a'` is `b_M` (uniqueness of arrival positions of a point for a direction).
* (M3) cyclic key order: if `a' ∉ P`, `(ka, ka') ∩ P = (ka, e]` and its complement in `P` is
  `[s, ka)`; if `a' = b_M ∈ P`, the side is `(ka, kb)` or its complement within `P`. Which side
  contains `A_j` is read off the keys.
* (M4) `RestoreTree.decide_side` in `chainModel Cα` (positions agreeing with those of `P`) turns
  the part of `P` into the child of `k`.

When both `a_M`, `b_M` are in `P` and the test at `a_M` leaves `X` after `a_M`, test `b_M` (in the
direction of `k` reversed) to place `X` relative to `b_M`.

Invariant: if the good `X` (a walk vertex of `P`) is on the boundary of a region below the
current node, the descent finds a success. Leaf: test both directions at every walk vertex of
the leaf region's arcs inside `P` (`≤ 5 (γ' + 1)` vertices).

Cost per ordered pair `(i, j)`: `≤ G γ` pieces × (`2 · depth` tests + leaf tests), depth
`decDepth 4 k = 4 ⌈log₂ (k+1)⌉ + 1`.

Spec check needed: `FindOK`'s cost `κ d · F γ · G γ · (H γ + ⌈log₂ γ⌉ + 1)` vanishes if
`F γ = 0`; a test costs `testκ d · (F γ + 1)`. Need `1 ≤ F γ` (from `ShooterOK`, or a spec
amendment `F γ + 1`).

## Progress
- DONE `RestoreSearchGood.lean`: `GoodCand`, `full_ray`, `good_of_full`, `exists_good` (Lemma 3.3
  ⇒ a good candidate: walk vertex `X`, direction `σ`, exit `T`), `good_succ` (the test at a good
  candidate succeeds), `exit_unique`.
- NEXT (D5) arc closure: an admissible chord `e ∉ S` with `e ∩ D ⊆ R`, attached at `(p, t)`, has
  `p + t` in a closed arc of `R`. Case A (no chord of `S` attached at `(p, t)`): `attachFace` for
  `e` in `insert e S` (regions touching `e` are inside `R`), then `exists_arc_around` at a
  non-cut key just after. Case B (a chord `c ∈ S` at `(p, t)`; then `t = 0` and `c`, `e` are the
  two horizontal rays of a vertex sector of angle > π, which contains a half-disk): `attachFace`
  for `c` in `S` and `R` touches `c` (via the half-disk), so `R` is faced just after or before.
  Tools: `SweepLocal.sector_free`, `ccw_half_left/right`, `SweepLabelJG.ccw_lower_left`.
- Then D1–D4 (descent step), leaf, RAM.

## D5 done: `attach_closedArc` (RestoreSearchArc.lean)

## Descent design v2

**Finding R-D1 (spec, internal).** `IsDecomp` allows degenerate decompositions: a leaf code (or an
out-of-range odd code) may have other leaves hanging below it, and a chord node's child may be the
root. Then a descent can stop at a "leaf" whose region is not the target, or loop. The builder
(`NFDecompFinal2.isDecomp_final`) produces a genuine tree (`below_iff`, `slot_facts`,
`other_side`). Amendment: add to `IsDecomp`
* (N1) `∀ r r', r < nRegions → r' < nRegions → Below (2r+1) r' → r' = r`;
* (N2) for `k < nChords`, `lo`/`hi` of `dnode k` are valid codes (`even ∧ /2 < nChords` or
  `odd ∧ /2 < nRegions`) different from `root`;
* (N3) `root` is a valid code.
Then a descent from the root through children visits at most `d` chord nodes (depth clause: a
node reached in `i` steps with `parentCode^[j] = root`, `j < i` would make a child the root).

**Per piece, per stretch** (`PieceWalk`: 1 or 2 stretches; stretch = M-offsets `o₀ + [0, L]` ↔
`Cα` positions `g' + [0, L]`). Test piece ends and the stretch junction (both directions). Target:
the good vertex `X` at offset `d_X ∈ (0, L)`; `T` = region of `N_α` faced just after `X`'s `Cα`
key. Invariant: `Below x T` at the current code `x`.

**Node `2k`** (chord `k`, attachments `a_α`, `b_α` in `Cα`'s walk; `K_k` = those at offsets in
`(0, L)`): for each end in `K_k`, test it in both directions (success ⇒ done; this covers
`X ∈ {a, b}`); the test in the direction of `k` is valid and hits (M1), giving `a'`;
`Good(a)` = offsets of `(0, L)` on the `A_j` side of `aa'` (prune). (M2') if `a'`'s key lies in
the stretch interior then `a' = b` and `b_α` is at that offset. Hence `∩ Good ∩ (0,L) \ K_k` lies
on one side of `k` (case analysis: no end in stretch / one / two), and `decide_side` picks the
child (reference: a position facing `dn`, from the arc records of region `dn`).

**Leaf `2r+1`**: (N1) ⇒ `r = T`; `X`'s key is in `[a0, b0)` for an arc of `T`; test every `Cα`
walk vertex of every arc of `r` whose offset is in `(0, L)`, both directions
(`≤ #arcs · (γ' + 8)`).

**Kind-0 pieces**: test every walk vertex in the piece's closed key interval (≤ 10: arcWt ≤ 1 and
at most 7 uncounted edges).

M1 (validity at a node end): direction of `k` in `Cα`'s left sector at `a_α` ⇒ in `M`'s
(`Agree.sideLeft_eq`, offset > 0); the ray chord is admissible, not in `S` (else `a` is a cut,
but it is strictly inside `A_i`), and its open part is free of `S` (an overlapping `S`-chord would
be attached at `a`) and starts in `R` (sector near a non-cut position, as in `attach_closedArc`).
M2': open `k` avoids `Cα.set` (`Cα.dom`), `b ∈ Cα.set` is an `M`-walk point, `b` on the slit is
impossible (height above the chain), `b` off the box ⇒ beyond `b` is off the box.

Steps: S1 spec amendment R-D1 + builder proof; S2 descent depth; S3 geometry (M1, M2', decision,
leaf, kind-0 count); S4 RAM programs; S5 `FindOK`, `FindSpec`.

## Finding R-D2: `CutterOK` kind-1 pieces
Added: `Cα.P = Qof P` (so `chainModel Cα` is a good model: `decide_side`, `attach_unique`) and
"the piece's walk vertices are `Cα.vertex d` (up) or `Cα.vertex (m - d)` (down)". The search
reads the direction by one height test (vertex `s` of the piece vs `Q.vtx Cα.s`, distinct
heights), then `J ∈ {0, m}`, `g' = 6 + tpos Cα J`, the stretches as in `pieceWalk_tour`, and the
height vertex of the piece vertex at offset `d` is `(Cα.s + d)` or `(Cα.s + m - d)` mod `n`.
The concrete cutter proves both (`kind1_facts`, `hV`, `tourV_up/down`).

## Search RAM layout (plan)
Registers `81011 …` (band bRestore, below the test's `83000`):
* loop indices: arc pair `(i, j)` over `(N.region r).arcs`, piece index, stretch index,
  descent code `x` with fuel, leaf arc index, vertex index;
* per piece: `s`, `e`, kind, chain descriptor, NF handle, `Cα.s`, `Cα.m`, direction, `g'`,
  `L₁`; per stretch: M-offset base `g`, Cα base, length `L`;
* per node: chord record `(h, lp, rp, up, dn)`, the two end offsets and "in stretch" bits,
  test results (valid, hit, far, side bit `s_E`), witness offset `u`, `side(u)`, `side(dn ref)`;
* a global success flag `81007` and the triple `81008 … 81010`.
Every test call: write `83000 … 83009` (model, NF, region, γ, ctx, candidate, height vertex,
direction bit, degree cap), run `testS`, read `83010 … 83017`; on success copy the triple and set
the flag; all later work is skipped when the flag is set (cost still bounded).

## Finding R-D3: halving codes
The RAM has no division; decomposition codes are `2k` / `2r+1`, and the descent must read the
node index `k` at every step. Halving by bits costs `O(log)`, giving `O(log² γ)` per piece, over
the `FindOK` budget (`H γ + clog γ + 1` per piece, for all oracles). Amendment: `MemCtx.Halves`
(the context stores `⌊x/2⌋` for `x ≤ n` at the address read at `g + 3`; `gradeCtx` has it,
`gradeCtx_halves`), a hypothesis of `FindSpec`, `RestoreSpec(Local)`, `MergeSpec` (threaded like
`CapLocal`). Codes of a canonical normal form of a piece are `≤ 2 c (2 m + 8) + 3 = O(n)`
(`nChords · (γ' + 1) ≤ c (2m + 8)`), so `x / 2` = `(n/2)` added once per subtraction of
`2 ⌊n/2⌋` (constant many) plus one table read. **WP-M must supply `X.Halves`** for its context.

## Finding R-D4: simplicity of the descriptor's chain
`TestOK` needs `C.P.Simple` for the chain of the model descriptor in memory (hole cover lemmas);
`FindOK`/`RestoreSpec` only had `HostRegular` for it, and `Ok → OkModel` names an abstract chain
whose polygon need not be the descriptor's. Amendment: the same clause with `C.P.Simple` in the
preconditions of `FindOK`, `RestoreSpec`, `RestoreSpecLocal`; the driver keeps it (`simpKeep`),
the merge proves it from `J.whole.P.Simple` and host uniqueness.

## Finding R-W1: the word bound of host curves
The search adds two walk positions of a chain model (`(g + d) mod n` with `g, d < n`), values up to
`2 (128 n + 7)`; `hostWords n = 128 n + 8` did not admit them.  Amendment: `hostWords n = 256 n + 16`
(all specs only assume `hostWords P.n ≤ W`; the top level chooses the word bound).  Consumers that
used `hostWords` as an upper bound for chain sizes now use the concrete `2 m + 9 ≤ 128 n + 8`
(`SEnv.hm2'`).

## Finding R-C1: the kinds of the cutter's pieces
`CutterOK` constrained kind-0 and kind-1 pieces but allowed other kinds, which the search cannot
cover (nothing bounds such a piece).  Amendment: `∀ i < q, pc i 4 ≤ 1` (the concrete cutter's
pieces satisfy `PcOK`, whose kind is `0` or `1`).

## Finding S-1 (sweep): one sweep serves both sides

The fusion's side-1 queries are the endpoint queries of the chords of `S₂` (`sweepEndQ`) plus at
most three point queries (the top of `C₂` both ways, the cap query).  What an endpoint `a` of
`c ∈ S₂` sees along `c` is a chord of `F₂⁺` found by the side-0 sweep along `C₁` (an event with
origin `a`) or `c` itself, and the ≤ 3 point queries are answered by brute force.  So
`SweepSpec` now requires, on side `1`, `L = sweepEndQ N₂.chords ++ L₁` with `L₁.length ≤ 3`;
the fusion driver passes exactly that list.  This removes the side-1 mirror of the sweep (where
lemma (K) fails with ties at the top of `C₁`).  Also applied: the F2 change dropping
the `TopStrict J.right` hypotheses.
