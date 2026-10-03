# Down phase: math interface for the driver (WP-M, math side)

Work package: WP-M, math side. Consumer: the driver (`DownPhaseDrvR*.lean`,
`docs/design-downphase-driver.md`).
Every statement below compiles, has no `sorry`, and depends only on `propext`,
`Classical.choice`, `Quot.sound`. Namespace `Chazelle.Core.DownDrv` unless stated otherwise.
Build: `lake build Chazelle.Core.<File>`.

Notation: `I := interiorModel Q`, `kept R F₁ := Extract.kept R F₁ = {c ∈ F₁ | (c ∩ R).Nonempty}`,
`Q.mir` the reflection `x ↦ -x` (same vertex order), `mirF S` the reflected family,
`C.mir` the reflected chain (same `s`, `m`).

## 1. Extraction for both orientations (F-D7) — `DownPhaseMirrorExtract.lean`

### 1.1 The orientation-free extraction predicate

```lean
structure ExtractOK (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (C : Chain) : Prop where
  loc : ∀ {F₁}, F₁ ⊆ (chainModel C).Adm → ∀ c ∈ Extract.kept R F₁,
    c ∈ (interiorModel Q).Adm ∧ c ∩ (interiorModel Q).D ⊆ R
  region : ∀ {F₁ V}, V ∈ (interiorModel Q).regions (S ∪ Extract.kept R F₁) → V ⊆ R →
    ∃ U ∈ (chainModel C).regions F₁, V ⊆ U
  weight : ∀ {F₁}, F₁ ⊆ (chainModel C).Adm → F₁.Finite → ∀ {U}, U ∈ (chainModel C).regions F₁ →
    ∀ {V}, V ⊆ R → V ⊆ U →
      (interiorModel Q).weight (S ∪ Extract.kept R F₁) V ≤ (chainModel C).weight F₁ U
  deg : ∀ {F₁}, F₁ ⊆ (chainModel C).Adm → F₁.Finite → ∀ {U V}, V ⊆ R → V ⊆ U →
    (interiorModel Q).deg (S ∪ Extract.kept R F₁) V ≤
      (chainModel C).deg F₁ U + (interiorModel Q).deg S R
```

### 1.2 Producing `ExtractOK`

* Counterclockwise host (`LeftInside Q`; the host chain in increasing index order):
  ```lean
  theorem extractOK_host (X : Extract.Ctx Q S R) {g : ℕ} (hg : g < nk (interiorModel Q) S R)
      (hgc : ChordGap (interiorModel Q) S R g) : ExtractOK Q S R (hostChain Q S R g X.three)
  ```
* Clockwise host (`¬ LeftInside Q`): the RAM chain `C` over `Host.poly Q H` (increasing runs)
  is the mirror of the host chain of the mirrored region:
  ```lean
  theorem extractOK_cw (X : Extract.Ctx Q S R) {C : Chain} {g : ℕ}
      (hg : g < nk (interiorModel Q.mir) (mirF S) (mir '' R))
      (hgc : ChordGap (interiorModel Q.mir) (mirF S) (mir '' R) g)
      (hC : C.mir = hostChain Q.mir (mirF S) (mir '' R) g (ctx_mir X).three) :
      ExtractOK Q S R C
  ```
* Either orientation (file `DownPhaseDrvMStep.lean`):
  ```lean
  theorem extractOK_region {R} (X : Extract.Ctx Q S R) {C : Chain}
      (h : (∃ g, ∃ (hg : g < nk (interiorModel Q) S R), ChordGap (interiorModel Q) S R g ∧
              C = hostChain Q S R g X.three) ∨
           (∃ g, ∃ (hg : g < nk (interiorModel Q.mir) (mirF S) (mir '' R)),
              ChordGap (interiorModel Q.mir) (mirF S) (mir '' R) g ∧
              C.mir = hostChain Q.mir (mirF S) (mir '' R) g (ctx_mir X).three)) :
      ExtractOK Q S R C
  ```
* Helpers:
  * `ctx_mir (X : Extract.Ctx Q S R) : Extract.Ctx Q.mir (mirF S) (mir '' R)`;
  * `chain_mir_eq_hostChain (hP : C.P.mir = hostPoly Q' S' R') (hs : C.s = (g+1) % nk (interiorModel Q') S' R') (hm : C.m = nk (interiorModel Q') S' R' - 1) : C.mir = hostChain Q' S' R' g h3`;
  * `hostPoly_desc_mir (Q) (H : Host) : H.poly Q.mir = (H.poly Q).mir` — a host description
    read in `Q.mir` is the mirror of the same description read in `Q`; so for a clockwise `Q`,
    H-R1 is "`H.poly Q.mir = hostPoly Q.mir (mirF S) (mir '' R)`" (the counterclockwise H-R1 for
    the mirrored data), and `C.mir.P = (H.poly Q).mir = H.poly Q.mir`;
  * `extractOK_of_mir (hQ : Q.Simple) (hP : C.P.Simple) : ExtractOK Q.mir (mirF S) (mir '' R) C.mir → ExtractOK Q S R C`;
  * `kept_mir`, `mirF_step`: `mirF (S ∪ kept R F) = mirF S ∪ kept (mir '' R) (mirF F)`.

### 1.3 The kept-chord test (X-R1), both orientations

* Counterclockwise (`DownPhaseDrvOrient.lean`, existing): `kept_iff_host` — test at the left end
  `(a, y)`: `∃ p t, p < (hostPoly Q S R).n ∧ 0 ≤ t ∧ t < 1 ∧ sidePt H p t = (a, y) ∧
  sideCcw (sideNext H p - (a, y)) eX (sidePrev H p t - (a, y))`, `eX = (1, 0)`.
* Clockwise (`DownPhaseMirrorExtract.lean`, new):
  ```lean
  theorem kept_iff_host_cw (X : Extract.Ctx Q S R) {C : Chain} {g : ℕ}
      (hg : g < nk (interiorModel Q.mir) (mirF S) (mir '' R))
      (hgc : ChordGap (interiorModel Q.mir) (mirF S) (mir '' R) g)
      (hC : C.mir = hostChain Q.mir (mirF S) (mir '' R) g (ctx_mir X).three)
      {y a b : ℝ} (hc : IsHChordIn C.dom y a b) :
      (hseg y a b ∩ R).Nonempty ↔ ∃ (p : ℕ) (t : ℝ),
        p < C.P.n ∧ 0 ≤ t ∧ t < 1 ∧ sidePt C.P p t = ((b, y) : Point) ∧
          sideCcw (sidePrev C.P p t - ((b, y) : Point)) eXneg (sideNext C.P p - ((b, y) : Point))
  ```
  with `eXneg = (-1, 0)`: the test is at the **right** end, on the RAM's own host polygon
  `C.P` (no mirrored coordinates), with the sector arguments swapped.

## 2. One level for arbitrary region chains — `DownPhaseDrvMStep.lean`

```lean
theorem downStepG_level (hQ : Q.Simple) (hFam : (interiorModel Q).ChordFamily Q S)
    (hdeg : (interiorModel Q).DegLe S 4) {DH μ : ℕ} (C : Set Point → Chain)
    (F : Set Point → Set (Set Point))
    (hEx : ∀ R ∈ (interiorModel Q).regions S, ExtractOK Q S R (C R))
    (hF : ∀ R ∈ (interiorModel Q).regions S,
      (chainModel (C R)).ChordFamily Q (F R) ∧ (chainModel (C R)).DegLe (F R) DH ∧
        (chainModel (C R)).Semigranular (F R) (gamma1 μ)) :
    (interiorModel Q).ChordFamily Q (stepFam Q S F) ∧
      (interiorModel Q).DegLe (stepFam Q S F) (DH + 4) ∧
      (interiorModel Q).Semigranular (stepFam Q S F) (2 ^ (Cost.ceilBeta μ + 12)) ∧
      stepFam Q S F \ S ⊆ ⋃ R ∈ (interiorModel Q).regions S, F R
```
(`downStepG` is the same with general `d₀ D γ`.) This replaces `DownStep.downStep_level` for
the driver: the chain of each region may be of either orientation. Note `S.Nonempty` is not
needed here (it is inside `Extract.Ctx`, needed only to produce `ExtractOK`).

## 3. M-M1: junction genericity — `DownPhaseMathJunc.lean` (namespace `Chazelle.Core.DownMath`)

```lean
-- the three host points at the junction positions are vertices of Q with distinct indices
theorem sharedGeneric_of_vtx {Q : Polygon} (hdh : DistinctHeights Q) {H : Host} {J : Merge.Junction}
    (hP : J.P = H.poly Q) {a b c : ℕ} (ha : a < Q.n) (hb : b < Q.n) (hc : c < Q.n)
    (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hu : (H.pts Q.n).getD ((J.s + (J.m₁ - 1)) % (H.pts Q.n).length) (.vtx 0) = .vtx a)
    (hv : (H.pts Q.n).getD ((J.s + J.m₁) % (H.pts Q.n).length) (.vtx 0) = .vtx b)
    (hw : (H.pts Q.n).getD ((J.s + (J.m₁ + 1)) % (H.pts Q.n).length) (.vtx 0) = .vtx c) :
    SharedGeneric J
-- padding rule M2: the shared vertex is host point `k` (1 ≤ k < ℓ) of a run item
theorem sharedGeneric_run {Q : Polygon} (hn : 3 ≤ Q.n) (hdh : DistinctHeights Q)
    {H₁ H₂ : Host} {a ℓ k : ℕ} {J : Merge.Junction} (hP : J.P = (H₁ ++ HostItem.run a ℓ :: H₂).poly Q)
    (hk1 : 1 ≤ k) (hkl : k < ℓ)
    (hj : (J.s + J.m₁) % J.P.n = (H₁.pts Q.n).length + k) : SharedGeneric J
```
Helpers: `host_poly_n`, `host_poly_vtx`, `pts_append`, `pts_cons`, `pts_append_run`,
`chain_vertex_host` (`C.P = H.poly Q → C.vertex k = ((H.pts Q.n).getD ((C.s + k) % N) _).eval Q`).

## 4. D10: the chord count (I3) across the levels

### 4.1 Arithmetic — `DownPhaseMathCount.lean` (namespace `DownMath`)

The count function for `InvAt cnt` (driver's (I3) `K 2^⌈βλ⌉ ≤ cnt λ (2^p + 2^⌈βλ⌉)`):
`cnt A B : ℕ → ℕ` (computable; `A` = restoration factor `2^t`, `B = 560 (D_H + 2)`), with
```lean
theorem cnt_le_cntMax {A : ℕ} (hA : 1 ≤ A) (B lam : ℕ) : cnt A B lam ≤ cntMax A B
theorem cntBase_le_cnt {A : ℕ} (hA : 1 ≤ A) (B lam : ℕ) : cntBase A B ≤ cnt A B lam   -- ≥ 2520
-- one level: λ ↦ μ = ⌈βλ⌉ + 11
theorem cnt_step {A B : ℕ} (hA : 1 ≤ A) {lam p K K' n G : ℕ} (h16 : 16 ≤ lam) (hlp : lam ≤ p)
    (hK : K * 2 ^ Cost.ceilBeta lam ≤ cnt A B lam * (2 ^ p + 2 ^ Cost.ceilBeta lam))
    (hn : n ≤ 2 ^ p + 1) (hG : 2 ^ Cost.ceilBeta (Cost.ceilBeta lam + 11) ≤ G)
    (hK' : K' * G ≤ A * ((K + 1) * G + B * (n + 4 * K))) :
    K' * 2 ^ Cost.ceilBeta (Cost.ceilBeta lam + 11) ≤
      cnt A B (Cost.ceilBeta lam + 11) * (2 ^ p + 2 ^ Cost.ceilBeta (Cost.ceilBeta lam + 11))
-- the transition (λ = p)
theorem cnt_trans {A : ℕ} (hA : 1 ≤ A) (B : ℕ) {K K₀ n p : ℕ} (hn : n - 1 ≤ 2 ^ p)
    (hK₀ : K₀ * (gradeGran p + 1) ≤ 840 * (2 * (n - 1) + 1)) (hK : K ≤ K₀) :
    K * 2 ^ Cost.ceilBeta p ≤ cnt A B p * (2 ^ p + 2 ^ Cost.ceilBeta p)
```
(`G = gamma1 μ + 1 = 2 gradeGran μ + 16 ≥ 2^⌈βμ⌉`; `n ≤ 2^p + 1` from `n - 1 ≤ 2^p`.)

### 4.2 The level math — `DownPhaseMathLevel.lean` (namespace `DownMath`)

```lean
-- Lemma 2.3 in a chain model with its explicit constant
theorem lemma23_chain {C : Chain} (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)} {γ D : ℕ}
    (hF : (chainModel C).ChordFamily Q F) (hdeg : (chainModel C).DegLe F D)
    (hgran : (chainModel C).Granular F γ) : F.ncard * (γ + 1) ≤ 140 * (D + 2) * (2 * C.m + 1)
-- one level (merged region maps F R, granular γ, degree ≤ D_H; either orientation)
theorem level_count {Q : Polygon} (hQ : Q.Simple) {S : Set (Set Point)}
    (hFam : (interiorModel Q).ChordFamily Q S) {DH γ : ℕ}
    (C : Set Point → Chain) (F : Set Point → Set (Set Point))
    (hC : ∀ R ∈ (interiorModel Q).regions S, (C R).P.Simple ∧
      ((C R).m + 1 ≤ nk (interiorModel Q) S R ∨
        (C R).m + 1 ≤ nk (interiorModel Q.mir) (mirF S) (mir '' R)))
    (hF : ∀ R ∈ (interiorModel Q).regions S,
      (chainModel (C R)).ChordFamily Q (F R) ∧ (chainModel (C R)).DegLe (F R) DH ∧
        (chainModel (C R)).Granular (F R) γ) :
    (stepFam Q S F).ncard * (γ + 1) ≤ S.ncard * (γ + 1) + 560 * (DH + 2) * (Q.n + 4 * S.ncard)
-- the size hypotheses `hC` from the region chains
theorem hostChain_m_add_one (h3) : (hostChain Q S R g h3).m + 1 = nk (interiorModel Q) S R
theorem chain_m_add_one_of_mir (hC : C.mir = hostChain Q.mir (mirF S) (mir '' R) g h3) :
    C.m + 1 = nk (interiorModel Q.mir) (mirF S) (mir '' R)
-- restoration: one round (RoundData) at most doubles the count; t rounds
theorem round_ncard {M : Model} (hM : WalkAx M) {S E : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hE : Restore.RoundData M S E) : (S ∪ E).ncard ≤ 2 * S.ncard + 1
theorem rounds_ncard (K : ℕ → ℕ) (h : ∀ t, K (t + 1) ≤ 2 * K t + 1) (t : ℕ) :
    K t + 1 ≤ 2 ^ t * (K 0 + 1)
-- glue to `cnt_step` (A = 2^t, B = 560 (D_H + 2), G = γ + 1)
theorem level_bound {K K₁ K' A B n γ : ℕ} (h1 : K₁ * (γ + 1) ≤ K * (γ + 1) + B * (n + 4 * K))
    (h2 : K' + 1 ≤ A * (K₁ + 1)) : K' * (γ + 1) ≤ A * ((K + 1) * (γ + 1) + B * (n + 4 * K))
-- the transition input of `cnt_trans`
theorem trans_count {C : Chain} (hP : C.P.Simple) {Q : Polygon} {N : NF} {γ : ℕ}
    (hN : IsCanonicalNF (chainModel C) Q N γ 4) :
    (N.F (chainModel C) Q).ncard * (γ + 1) ≤ 840 * (2 * C.m + 1)
```
Use in the level: `K = |S|` (I3 at λ), `K₁ = |stepFam Q S F|` (`level_count` with
`γ = gamma1 μ`), `K'` the count after the `t` restoration rounds (`round_ncard` per round,
`rounds_ncard`), then `level_bound` and `cnt_step` give (I3) at `μ`.

## 5. H-R1 / H-R2: the driver's region host — `DownPhaseMathHR1.lean` (namespace `DownMath`)

```lean
theorem hostR1Spec : DrvR.HostR1Spec
```
exactly the statement of `DownPhaseDrvRObl.lean` (no extra hypotheses; `DegLe … 4` is unused).
Building blocks, usable separately (all namespace `DownMath`):
```lean
-- the walk-order points of `regHost` represent the host keys of `reg r` from index `i0` on,
-- the key before `i0` closes a chord gap `g`, and the items are well formed
theorem walk_rep (X : RegCtx Q L E reg r) (hli : li = true ↔ Mountain.LeftInside Q) :
    ∃ i0 g, RepFrom li Q S (reg r) ((walkItems li Q.n N r).flatMap (wpts li Q.n)) i0 ∧
      (…).length = nk I S (reg r) ∧ g < nk I S (reg r) ∧ ChordGap I S (reg r) g ∧
      (g + 1) % nk I S (reg r) = i0 % nk I S (reg r) ∧ HostWF Q.n (walkItems li Q.n N r)
-- a representing list evaluates to the rotated host polygon
theorem poly_of_rep (hli) (hdh) (hL : L.length = nk I S R)
    (hrep : ∀ j < nk I S R, RepPt li Q S R ((i0 + j) % nk I S R) (L.getD j (.vtx 0))) :
    (⟨L.map (SymPt.eval Q)⟩ : Polygon) = (hostPoly Q S R).rotate i0
-- extraction facts for the rotated / reversed-rotated host polygon (cw through the mirror)
theorem extractOK_rot (X : Extract.Ctx Q S R) (hg : g < nk I S R) (hgc : ChordGap I S R g)
    (hgi : (g + 1) % nk I S R = i0 % nk I S R) (hP : C.P = (hostPoly Q S R).rotate i0)
    (hs : C.s = 0) (hm : C.m + 1 = C.P.n) : DownDrv.ExtractOK Q S R C
theorem extractOK_rev (X : Extract.Ctx Q S R) (hg) (hgc) (hgi) (hPn : C.P.n = nk I S R)
    (hPv : ∀ k < nk I S R, C.P.vtx k = (hostPoly Q S R).vtx ((i0 + (nk I S R - 1 - k)) % nk I S R))
    (hPs : C.P.Simple) (hs : C.s = 0) (hm : C.m + 1 = C.P.n) : DownDrv.ExtractOK Q S R C
```
(`I = interiorModel Q`, `N = buildNF I Q L E`, `S = N.F I Q`.)
