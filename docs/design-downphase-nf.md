# Down phase: `HostFullDegSpec` and the sorted normal-form build (L1)

Work package: WP-M. Files: `Chazelle/Core/DownPhaseDeg*.lean` and
`Chazelle/Core/DownPhaseNF*.lean`.

## 1. `HostFullDegSpec` (done)

`hostFullDegSpec : HostFullDegSpec` with `D = 2 (64 + 1) = 130`, in `DownPhaseDegHost`.

* **`HSegObs.GoodH R S t`** (`DownPhaseDegSeg`) is `SegObs.Good` with two changes:
  * `up` becomes `le`, so segments may be horizontal;
  * `distinct` becomes `tmany`: at most `t` vertices at each height `|y| < R`.
* **The trapezoid** (`DownPhaseDegTrap`, `exists_trapH`):
  * its walls are non-horizontal;
  * a horizontal segment inside it would cross a wall at a vertex, which `no_vertex` excludes;
  * the obstacle points on an open side are vertices or points of horizontal segments
    (`top_sideH` and `bot_sideH`).
* **Sides** (`DownPhaseDegSide`):
  * `vert_between`: a vertex separates two side chords that are not joined through the domain;
  * `ncard_sideH`: at most `t + 1` chords touch a closed side. Each chord maps to the number of
    vertices to its left, and this map is injective.
* **Degree** (`DownPhaseDegCount`): `deg_leH` bounds the degree by `2 (t + 1)`. The proof is
  `SegObs.deg_le_four` with the new side count.
* **Instance** (`DownPhaseDegHost`):
  * `ChainObs.goodH` needs only `C.P.Simple` and a bound on vertices per height;
  * `host_ncard_le`: `H.poly Q` has at most `H.length` vertices at one height, using
    `DistinctHeights Q`;
  * `HostOk` then gives `t = 64`.

## 2. L1: `BuildNFSorted` — phase B over presorted events

### 2.1 Contract

The procedure is `sortedStmt`, in `DownPhaseNFSorted`. It uses the same bands as `BuildNFSpec`,
`{bBuild, bSort, bSign}`, and the same registers. The one new input register is `bBuild 4`, which
holds the address of the event list. Phases A and B never read or write `40004`.

```lean
def BuildNFSortedSpec : Prop :=
  ∃ (s : Stmt) (κ : ℕ), Meets s {bBuild, bSort, bSign}
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bBuild 0) ∧
      ∃ M L E, ModelDescAt c.nmem (rd c bBuild 0) (Qof P) M ∧ GoodModel M ∧
        rd c bBuild 2 = L.length ∧ rd c bBuild 1 + 3 * L.length ≤ c.nreg ALLOC ∧
        ChordListAt c.nmem (rd c bBuild 1) L ∧ ChordTriplesOK M (Qof P) L ∧
        rd c bBuild 4 + 2 * L.length ≤ c.nreg ALLOC ∧
        seg c.nmem (rd c bBuild 4) (2 * L.length) = E ∧
        E.Perm (List.range (2 * L.length)) ∧ E.Pairwise (codeLe M (Qof P) L))
    (fun P c c' => ∀ M L, ModelDescAt c.nmem (rd c bBuild 0) (Qof P) M →
      rd c bBuild 2 = L.length → ChordListAt c.nmem (rd c bBuild 1) L →
        c.nreg ALLOC ≤ rd c' bBuild 3 ∧
        NFWithin c'.nmem (rd c' bBuild 3) (c'.nreg ALLOC)
          (buildNF M (Qof P) L (seg c.nmem (rd c bBuild 4) (2 * L.length))) ∧
        IsNF M (Qof P) (buildNF M (Qof P) L (seg c.nmem (rd c bBuild 4) (2 * L.length))) ∧
        (buildNF …).chords.map (fun r => (r.h, r.lp, r.rp)) = L ∧ (buildNF …).dec = [])
    (fun _ c => κ * (rd c bBuild 2 + 1))
```

* **The input is the ordering `E` itself.** Event code `2i` or `2i + 1` is an end of chord `i`
  of `L`. `E` is a permutation of `range (2K)` sorted by `codeLe`, meaning walk key then tie bit.
  It is exactly what phase A's sort produces.
* **Keeping the order.** The down-phase driver keeps `E` sorted by splicing (WP-M §2.3 (g)):
  * new chords are appended to `L`;
  * their two codes go into the gap of their arc.
* **The output is `buildNF M Q L E` for the given `E`.** Unlike `BuildNFSpec`, which only
  guarantees some sorted `E`, the result is determined by the input. The driver can therefore
  read the output's event order (`N.seq`) back off `E`.
* **Math.** `IsNF`, the chord list and `dec = []` come from `BuildNF.isNF_goodModel`.

### 2.2 Program

```
sortedStmt := constN 43250 0 ;
  if r43250 < r40002 then (setupA ; recLoop ; copyN 30005 40004) ; phaseB else zeroCase
```

* `setupA` and `recLoop` build the records at `T = ALLOC`. They also fill the unused code list at
  `T + 8K`, which keeps the proof identical to phase A's.
* `copyN 30005 40004` points phase B's event pointer `SE` at the caller's list, which lies below
  `ALLOC ≤ H`. That meets `SE + 2K ≤ H`, and memory below `H` is unchanged.
* Phase B is `phaseB_exec`, unchanged.

### 2.3 Cost

The steps add up to at most `24000 (K + 1)`, so `κ = 24000`:

| Part | Steps |
|---|---|
| test | `1` |
| setup | `15` |
| records | `≤ 32K + 2` |
| copy | `1` |
| phase B | `≤ 23604K + 200` |

The room needed is `H + sizeB K = ALLOC + 10K + 35K + 22`, which is at most `κ (K + 1)`. For
`K = 0`, `zeroCase` costs `≤ 110`.

## 3. A1: dropping the augmented chords at the base

At the base of the down phase, `S ∪ new ⊇ Full` holds. `OutputSpec` needs `N.F = Full` exactly,
so every chord of `S ∪ new` that is not a vertex chord is removed. The event order is kept, and
the build is then `BuildNFSorted` (§2). Files: `DownPhaseBase*.lean`.

### 3.1 Which chords are vertex chords (math, `DownPhaseBaseMath`)

The interior walk `W` is `Q` itself if `LeftInside Q`, and `Q` reversed otherwise. Its edge `p`
starts at the input vertex
`wStart li n p = if li then p else n - 1 - p`.
A triple `x = (h, lp, rp)` is **kept** when `h = wStart li n lp` or `h = wStart li n rp`.

**`mem_full_iff`.** Assume `Q` is simple with distinct heights, and `x` is an attached admissible
record of `interiorModel Q`. Then `(recOf x).toSet I Q ∈ I.Full` if and only if `x` is kept.

* **If kept.** The end is `pos ⟨p, h+1⟩ = Q.vtx h`, because the parameter is `0`. So the
  interior chord `hseg` starts or ends at vertex `h`. This gives `DirInterior Q h (±1)`, so
  `chordSet Q h (±1)` is in `chords Q`. It shares an interior point with the record's chord, so
  the two are equal (`FullDegInt.eq_of_common`).
* **If in `Full`.** The chord is `chordSet Q i σ`, so it contains `Q.vtx i` with `i = h` (distinct
  heights).
  * `Q.vtx h` is on the boundary, so it is an endpoint of the record's chord, that is
    `pos ⟨p, h+1⟩` for `p = lp` or `p = rp`.
  * `SideAttach` gives a parameter `t ∈ [0, 1)` on walk edge `p`.
    * If `t = 0`, then `Q.vtx h` is the edge's start, so `h = wStart`.
    * If `t > 0`, then `Q.vtx h` lies on that `Q` edge and is not its start. It cannot be the end,
      since `t < 1` and heights are distinct. It cannot be an interior point, since `Q` is simple.
* **Consequence.** The kept family equals `family L ∩ Full`. If `family L ⊇ Full`, the kept family
  is `Full`.

### 3.2 Renumbering (math)

Let `L' = L.filter keep` and `rank i = |(L.take i).filter keep|`. The event code `c` (chord
`c / 2`, side `c % 2`) becomes `2 · rank (c / 2) + c % 2`. The new event list is
`E' = (E.filter (kept ∘ (· / 2))).map newCode`. It has these properties:
* `wposOf L' (newCode c) = wposOf L c`, so `codeLe` and `E'.Pairwise (codeLe I Q L')` carry over;
* `E'.Perm (range (2 |L'|))`;
* `ChordTriplesOK I Q L'`.

### 3.3 Contract (`DropAugSpec`, band `bDown`)

```lean
def DropAugSpec : Prop :=
  ∃ (s : Stmt) (κ : ℕ), Meets s {bDown}
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧ rd c bDown 0 + 2 ≤ c.nreg ALLOC ∧
      c.nmem (rd c bDown 0) = 1 ∧ ∃ L E,
      (c.nmem (rd c bDown 0 + 1) = 1 ↔ Mountain.LeftInside (Qof P)) ∧
      rd c bDown 2 = L.length ∧ rd c bDown 1 + 3 * L.length ≤ c.nreg ALLOC ∧
      ChordListAt c.nmem (rd c bDown 1) L ∧ ChordTriplesOK I Q L ∧
      rd c bDown 3 + 2 * L.length ≤ c.nreg ALLOC ∧ seg c.nmem (rd c bDown 3) (2 * L.length) = E ∧
      E.Perm (range (2 * L.length)) ∧ E.Pairwise (codeLe I Q L))
    (fun P c c' => ∀ L, rd c bDown 2 = L.length → ChordListAt c.nmem (rd c bDown 1) L →
      let L' := keepL li n L; let E' := dropE li n L (seg c.nmem (rd c bDown 3) (2 * L.length))
      c.nreg ALLOC ≤ rd c' bDown 4 ∧ rd c' bDown 4 + 3 * L'.length ≤ c'.nreg ALLOC ∧
      ChordListAt c'.nmem (rd c' bDown 4) L' ∧ rd c' bDown 5 = L'.length ∧
      c.nreg ALLOC ≤ rd c' bDown 6 ∧ rd c' bDown 6 + 2 * L'.length ≤ c'.nreg ALLOC ∧
      seg c'.nmem (rd c' bDown 6) (2 * L'.length) = E' ∧
      family L' = family L ∩ I.Full ∧ ChordTriplesOK I Q L' ∧
      E'.Perm (range (2 * L'.length)) ∧ E'.Pairwise (codeLe I Q L'))
    (fun _ c => κ * (rd c bDown 2 + 1))
```

Here `I = interiorModel (Qof P)`. The inputs are:
* `bDown 0`: the interior model descriptor. Word `D` is `1`; word `D + 1` is the `LeftInside`
  bit.
* `bDown 1`, `bDown 2`: the chord list and its length `K`.
* `bDown 3`: the event list.

The outputs are fresh blocks above the old allocator:
* `bDown 4`: the new chord list;
* `bDown 5`: its length `K'`;
* `bDown 6`: the new event list.

They feed `BuildNFSorted` directly: `bBuild 1 ← bDown 4`, `bBuild 2 ← bDown 5`,
`bBuild 4 ← bDown 6`.

### 3.4 Program

* **Pass 1 (chords, `i < K`).**
  * Load `(h, lp, rp)` and test `keep`. This takes a few truncated subtractions and comparisons,
    with `n` from `inputSize`.
  * If the chord is kept, append the triple to `L'` and write the new codes `2j + 1` and `2j + 2`
    into a code table `X[2i]`, `X[2i+1]`, then increment `j`. Otherwise write `0, 0`.
* **Pass 2 (events, `t < 2K`).**
  * Read `c = E[t]` and `v = X[c]`.
  * If `v > 0`, append `v - 1` to `E'`.
* **Layout.** `L'` at `A₀`, `X` at `A₀ + 3K`, `E'` at `A₀ + 5K`. The new allocator is `A₀ + 7K`.
* **Cost.** Linear, `κ = 64` or so.

## 4. The down step as one math theorem (`DownPhaseStep*.lean`)

### 4.1 Statement

Let `Q` be simple, `I = interiorModel Q`, and `S` a nonempty chord family of `I` with
`I.DegLe S d₀`. For each region `R` of `S` we are given:
* a chord gap `g R` (`g R < nk I S R ∧ ChordGap I S R (g R)`, from `exit_chordGap`);
* a family `F R` of `chainModel C_R`, where `C_R = hostChain Q S R (g R)`. It must satisfy
  `ChordFamily Q`, `DegLe D` and `Semigranular γ`.

This is exactly what the merge chain of the region produces. `MergeSpec`'s post gives
`IsCanonicalNF (chainModel C_R) Q N γ₁ D_H`, whose `IsNF` part gives `ChordFamily Q`. The RAM
side is Lemma 4.1 or Brute, then B3′ (`BoxT.boxTransport_nf`), then BuildNF/Granularize in the
`R*`-chain model, then the merges.

Define `stepFam Q S F = S ∪ ⋃ R ∈ I.regions S, kept R (F R)`. Then **`downStep`** states:
* (X1) `I.ChordFamily Q (stepFam Q S F)`;
* (X3) `I.DegLe (stepFam …) (D + d₀)`;
* (X2) `I.Semigranular (stepFam …) γ`;
* (X4) `stepFam … \ S ⊆ ⋃ R, F R`, which gives the chord count.

### 4.2 Proof: independence across regions (`DownPhaseStepLocal`)

The per-region theorems (`chordFamily_kept`, `deg_kept`, `weight_kept`, `exists_chain_region`,
`kept_local`) are about `T_R = S ∪ kept R (F R)`. Chords kept for another region `R'` meet the
domain only inside `R'`, which is open and disjoint from `R`. So, for a region `V ⊆ R` of the
full family `T`, and for every `G` with `T_R ⊆ G ⊆ T`:
* `V` is a region of `G` (`region_restrict`);
* the chords of `T` touching `V` are those of `G` (`touch_restrict`);
* `weight T V = weight G V` (`weight_restrict`). The proof removes the chords of other regions
  one at a time with `Gran.weightLocal`.

Every region of `T` lies in a region of `S`. So the degree and weight of `V` in `T` are those in
`T_R`, and these are bounded by the per-region theorems:
* degree: at most `deg_{C_R} U + deg_S R ≤ D + d₀`;
* weight: at most `weight_{C_R} U ≤ γ`.

### 4.3 The level instance (`downStep_level`)

Take `d₀ = 4` (invariant I1), `D = D_H` (`HostFullDegSpec`) and `γ = γ₁ = 2 γ'_μ + 15`, where
`μ = ⌈βλ⌉ + 11`. The terms of `γ₁` come from:
* leaves that are `γ'_μ`-canonical;
* B3′, which gives `2γ'_μ`;
* at most 15 merges with `fuseLoss = 1`.

The result is the pre-restoration invariant: degree at most `D_H + 4`, and weight at most
`γ₁ ≤ 2^(⌈βμ⌉ + 12)` (`gamma1_le`). The latter is the (I2) bound of the next level's index `μ`.
Interior restoration (E7-B, WP-E `restore_exists`) then brings the degree back to 4. It only adds
`Full` chords and keeps semigranularity.

## 5. Status

All of the following compile, with no sorry, axiom or native_decide:
* §1: `hostFullDegSpec` (`DownPhaseDeg{Seg,Trap,Side,Count,Host}`).
* §2: `buildNFSorted : BuildNFSortedSpec` (`DownPhaseNFSorted`).
* §3: `DownBase.dropAug : DropAugSpec` (`DownPhaseBase{Full,List,Ram,Loop1,Loop2,Spec,Main}`).
* §4: `DownStep.downStep` and `DownStep.downStep_level` (`DownPhaseStep{Local,Main}`).
