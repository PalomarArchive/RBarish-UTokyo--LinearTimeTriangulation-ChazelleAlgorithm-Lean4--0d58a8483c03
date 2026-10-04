# Lemma map for Chazelle, "Triangulating a Simple Polygon in Linear Time"

Source: Bernard Chazelle, *Discrete & Computational Geometry* 6 (1991), 485–524.
File: `/mnt/user-data/uploads/polygon-triang.pdf` (40 PDF pages; scanned, no text layer).

Page convention used throughout: **journal page = PDF page + 484** (journal p. 485 = PDF p. 1, journal p. 524 = PDF p. 40). Citations below are written `p. J / PDF p. N`.

Transcription notes. Text was transcribed from the page images and cross-checked against a Tesseract OCR pass. Prose quotations are word for word to the best of the transcription (including the paper's own typos, marked *[sic]*). Displayed formulas are re-typeset from the images in plain Unicode/LaTeX-like notation; the paper uses subscripts, ceilings ⌈·⌉ and superscripts that do not survive OCR, so anyone doing a fidelity review should confirm formulas against the page images at the cited PDF pages. Paper notation: ∂C is the *double boundary* of a curve C; V(C) is the (horizontal) visibility map; γ is granularity; ᾱ denotes the portion of C underlying an arc α of ∂C.

---

## 1. Model of computation, arithmetic, and degeneracy handling

### 1.1 What the paper says about the machine model

The paper **never names a machine model** (no "RAM", "real RAM", "pointer machine", or "algebraic decision tree" anywhere in the text). The only statements bearing on the model are:

* Abstract, p. 485 / PDF p. 1: "Only elementary data structures are required by the algorithm. In particular, no dynamic search trees, finger trees, or point-location structures are needed."
* p. 486 / PDF p. 2: "Our main result is a linear-time deterministic algorithm for triangulating a simple polygon. The algorithm is elementary in that it does not require the use of any complicated data structure; in particular, it does not need dynamic search trees, finger trees, or any fancy point-location structures."
* p. 486 / PDF p. 2 (about prior work, not this paper): "In 1989 Kirkpatrick *et al.* [20] gave a new, conceptually simpler O(n log log n)-time algorithm, and they also derived an O(n log* n) bound for the case where vertices have polynomially bounded integer coordinates." — This is the only mention of integer vs. real coordinates in the paper; the present algorithm makes no such assumption and does not use it.
* Input representation, p. 497 / PDF p. 13: "Let P be the input polygonal curve (the one whose visibility map is sought) and let C be the subchain of P whose visibility map (or submap) we wish to represent. We assume that P is nonclosed; this is not restrictive since a little hole can always be punctured if it is closed to begin with. We assume that the edges of P are stored in a table (the *input table*) in the order in which they occur along the boundary of P. (A doubly linked list would also do.) Note that the notion of double boundary need not be encoded explicitly, i.e., no edges are duplicated in the table. The input table is read-only: it is never to be modified or even copied."
* Conceptual (not computational) perturbation, p. 490 / PDF p. 6: "In order to distinguish between the two sides of an edge, we give each edge of C an infinitesimal width so as to make the curve C into a very thin simple polygon. (This is just a conceptual device, so, in particular, no actual perturbation of the polygon needs to be performed on the computer.)"

**Floor / rounding:** the paper never uses a floor function on coordinates, never hashes, and never indexes by coordinate value. The only integer arithmetic is on indices/sizes: padding so that n = 2^p + 1 (p. 516 / PDF p. 32), grade arithmetic, and ceilings such as 2^{⌈βλ⌉} and 2^{⌈β log m⌉} (p. 516 / PDF p. 32) applied to *combinatorial* parameters (λ, log m), not to coordinates.

**Arithmetic on coordinates actually used (implicit real arithmetic / comparison model):** the algorithm needs (a) comparisons of y-coordinates (sorting chord endpoints within an edge "by considering y-coordinates", p. 507 / PDF p. 23; binary search "using, say, the y-coordinate of q as a query", p. 499 / PDF p. 15); (b) computing where a horizontal ray hits a line segment ("checking all the O(γ) edges of the region", p. 514 / PDF p. 30; "checking each chord for intersection with the vertical line", p. 514 / PDF p. 30); (c) orientation/side tests ("the local orientation of the hit", pp. 506, 514–515). No other numeric primitives appear. A formalization should therefore assume constant-time exact comparisons and ray–segment intersection on real (or rational) coordinates; the paper leaves this implicit.

**Pointer/table model:** the data structures are pointer-based (arc-structures "pointing directly into the input table", p. 497 / PDF p. 13; "standard edge/node adjacency fashion", p. 498 / PDF p. 14). Nothing requires random access by arithmetic on addresses beyond array indexing of the input table and the arc-sequence table (binary search, p. 498 / PDF p. 14).

### 1.2 General position / degeneracy assumptions — quoted

* **The single explicit assumption**, p. 488 / PDF p. 4 (opening of Section 2): "Following the tradition of visibility algorithms, we begin by restricting their applicability to polygons where no two distinct vertices have the same y-coordinate. Of course, the standard excuse still works: we can easily get around this assumption by applying the symbolic perturbation techniques of [10] and [31]."

  References cited for symbolic perturbation: **[10]** H. Edelsbrunner and E. P. Mücke, *Simulation of simplicity* (SoCG 1988); **[31]** C. K. Yap, *A geometric consistency theorem for a symbolic perturbation scheme* (SoCG 1988). The paper gives **no details** of how the perturbation interacts with the algorithm; it is asserted in one sentence.

* **Where the assumption is used**, p. 495 / PDF p. 11: "Since no two distinct vertices of C have the same y-coordinate, the degree of any node in a visibility tree cannot exceed 4." This bound (each region of V(C) is bounded by at most four chords: with distinct y-coordinates, a trapezoid's top and bottom sides each carry at most two chord pieces) is what "conformal" is modeled on (p. 488 / PDF p. 4: "'conformal' actually means degree at most 4"), and it is used in the proof of Lemma 3.3 (p. 511 / PDF p. 27: "the maximum node-degree is 4").

* **Horizontal edges:** never discussed as such. Under the no-two-vertices-share-a-y assumption, no edge of P is horizontal (a horizontal edge has two distinct endpoints with equal y). The paper does *create* horizontal edges internally in the down-phase and handles them by symbolic tilting, p. 519 / PDF p. 35: "We obtain S₁ and S₂ by application of Lemma 4.1, while T₁ and T₂ are computed directly (tilting the edges a₁b₁ and a₂b₂ symbolically to keep the merging algorithm from complaining later)." Here a₁b₁ and a₂b₂ are former *chords* (horizontal) temporarily treated as input edges (p. 520 / PDF p. 36: "Note that we treat the edges a₁b₁ and a₂b₂ as part of the input curve although they are not part of P."). The direction and rule of the symbolic tilt are **not specified**.

* **Collinear vertices / collinear edges:** the paper explicitly tolerates collinear pieces on region boundaries: p. 490 / PDF p. 6, regions of V(C) are "triangles or trapezoids with two horizontal segments and two nonhorizontal segments, all of which are possibly divided into several collinear edges (Fig. 2.1)." Also p. 513 / PDF p. 29, property (ii) of S*: "Although a given face might be very complex (i.e., incident upon many edges) its number of noncollinear edges is small, i.e., O(γ)." And p. 515 / PDF p. 31: "the double identification needed to find R might require a binary search among a large collection of collinear edges." No general-position assumption about collinearity of three vertices of P is made or needed (the algorithm only uses horizontal visibility).

* **Equal y-coordinates in the application section**, p. 522 / PDF p. 38 (Jordan sorting construction, where many vertices lie on the x-axis): "(Recall that to have many vertices with the same y-coordinate is not a serious problem.)" — this is again only an assertion, resting on the perturbation remark of p. 488.

* **Simplicity is assumed** for the input: p. 500 / PDF p. 16 "the input (simple and nonclosed) polygonal curve P"; p. 516 / PDF p. 32 "Let P be a simple nonclosed polygonal curve". Non-simple input is only discussed in §5 as an application ("In all likelihood the program will crash if the polygonal curve is not simple", p. 521 / PDF p. 37).

* **Closed vs. open:** p. 497 / PDF p. 13 (quoted above): a closed polygon is handled by puncturing "a little hole". No details on where the hole is punctured or how the two resulting endpoint duplicates are reconciled to obtain a triangulation of the closed polygon.

* **Reference point for orientation**, p. 489 / PDF p. 5: "Of course, this means restricting ourselves to curves that avoid that point, but this is only a minor inconvenience. From now on, we assume that the reference point is at (0, +∞)." Since P is finite, it avoids (0, +∞) automatically; chords, however, may wrap through infinity (see §3 below).

### 1.3 Summary for formalization

| Issue | Paper's handling | Location |
|---|---|---|
| Machine model | Not stated; implicitly comparison + ray/segment intersection in constant time; pointer/table structures | §1.1 above |
| Real vs. integer coordinates | Not stated; no floor/hash used | — |
| Equal y-coordinates | Assumed absent; "symbolic perturbation techniques of [10] and [31]" | p. 488 / PDF p. 4 |
| Horizontal input edges | Excluded by the above; internally created horizontal edges are "tilted symbolically" | p. 519 / PDF p. 35 |
| Collinear edges on region boundaries | Allowed; counted separately from "noncollinear edges" | pp. 490, 513, 515 |
| Closed input polygon | "a little hole can always be punctured" | p. 497 / PDF p. 13 |
| Non-simple input | Not handled (assumed simple) | pp. 500, 516 |
| Curves through (0, +∞) | Excluded ("minor inconvenience") | p. 489 / PDF p. 5 |

---

## 2. Numbered results, quoted, with proof summaries

The paper contains exactly: Lemmas 2.1, 2.2, 2.3, 2.4, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2 and Theorem 4.3. There are no numbered corollaries, propositions, or claims. (Two unnumbered "Remarks" follow Lemma 3.1 on pp. 507–508.)

### Lemma 2.1 — p. 492 / PDF p. 8

> **Lemma 2.1.** *If we remove a pair of mutually visible points from the double boundary of a simple polygonal curve, then no chord can connect the two resulting pieces.*

Proof (quoted, p. 492): "Let C₁ and C₂ be the two pieces of the double boundary resulting from the removal of a pair of visible points. Together with C₁ and C₂, the chord c connecting the two points subdivides the spherical plane into three polygonal regions (i.e., regions bounded by simple polygonal curves), one of which is the infinitesimally thin polygon C itself. Any chord connecting C₁ and C₂ lies outside the "polygon" C, so it must cross c. But this is impossible because chords are horizontal. □"

Summary. A purely topological/geometric fact: a chord c splits ∂C into two pieces; the Jordan curve theorem on the spherical plane (p. 489) gives three regions; any chord joining the two pieces would have to cross c, and two horizontal segments cannot cross. Depends on: the spherical-plane Jordan curve theorem (p. 489), the double boundary convention (p. 490). No constants. Used by: the visibility-tree argument (p. 492), Lemma 3.1's start-up (p. 503, "from Lemma 2.1, the chord a₀c₀ splits ∂C into two curves, each closed under visibility"), local shooting (p. 502, "regions are closed under visibility, which is a corollary of Lemma 2.1"). Note the proof silently uses that "cross" means proper crossing of two horizontal segments at different heights; if the two chords lie at the same y, they would be collinear — this is where the distinct-y assumption is implicitly needed for chord endpoints that are vertices (the augmented chords of §2.2 may have arbitrary heights, and the same argument applies since two horizontal segments never properly cross).

### Lemma 2.2 — p. 494 / PDF p. 10

> **Lemma 2.2.** *Let A₁, …, A_k be the counterclockwise enumeration of the (oriented) arcs of a nonempty submap region (as induced from the region's orientation). Then each A_i is oriented clockwise with respect to ∂C. Moreover, the sequence A₁, …, A_k also occurs clockwise around ∂C.*

Proof (quoted, p. 494): "The curve ∂C is homeomorphic to a circle embedded in the spherical plane. Adding a chord is topologically equivalent to connecting two points on the circle by a simple curve lying entirely on one side of the circle. The requirement that all these curves should be mutually disjoint induces a parenthesis system which immediately reveals the tree structure of the dual graph. This is similar to the parenthesis systems in Jordan sorting [18]. As an example, Fig. 2.5 depicts the topological equivalent of the submap of Fig. 2.4. From this perspective, the lemma should be completely obvious. □"

Summary. The double boundary ∂C is a Jordan curve; chords are pairwise-disjoint "outer" arcs on one side of it, which form a non-crossing (parenthesis) system; thus the dual graph is a tree and each region's boundary, read counterclockwise, visits its ∂C-arcs in the clockwise order of ∂C. The paper explicitly calls this "a simple topological proof" that the visibility tree is a tree (p. 492) and says the lemma "should be completely obvious". Cites [18] (Hoffman–Mehlhorn–Rosenstiehl–Tarjan, Jordan sorting) only as an analogy. Used by: §3.2 (at most two runs, p. 508), §2.2 tree of the submap (p. 495).

### Lemma 2.3 — p. 496 / PDF p. 12

> **Lemma 2.3.** *If C is a polygonal curve with n vertices, any γ-granular conformal submap of the (possibly augmented) visibility map of C has O(n/γ + 1) regions and each region is bounded by O(γ) edges.*

Proof summary (p. 497 / PDF p. 13). Assume the submap tree has ≥ 1 edge. Let E be the set of tree edges incident upon at least one node of degree < 3; "It is trivial to show by induction on the size of the tree that E accounts for at least a fixed fraction of all the edges." By granularity condition (ii), contracting any edge of E yields a region of weight > γ, i.e., an arc with more than γ nonzero-length edges; since a vertex of C yields at most four vertices of ∂C and removed chords leave no extra vertices, such an arc involves Ω(γ) distinct vertices of C. If merged regions were disjoint, pigeonhole gives |E| = O(n/γ + 1); they may overlap when two edges of E share a node, but "From the conformality of the submap, however, we know that a given vertex of C can be used at most a constant number of times in this counting argument". The second part (O(γ) edges per region) follows from conformality (bounded number of arcs, ≤ 4 chords hence ≤ 4 arcs) and weight ≤ γ. Depends on: definitions of weight, γ-granular (i)+(ii), conformal (degree ≤ 4). Constants: hidden; "fixed fraction", "at most four", "constant number of times". Used by: Lemma 3.1 (m = O(n₁/γ₁ + n₂/γ₂ + 1)), Lemma 3.4, Lemma 3.6 / S* has O(m/γ + 1) faces, Lemma 4.1 (reset cost).

### Lemma 2.4 — p. 500 / PDF p. 16

Setting (quoted, p. 499 / PDF p. 15): "Let D be a closed disk in the spherical plane, let D̄ be its boundary, and let ab denote a diametrical chord of D. Pick two distinct points c, d ∈ D̄ such that a, c, b occur in clockwise order (with respect to D), and let A be a simple curve lying inside D and running from c to d. Consider the circular arc that runs clockwise from d to c and let B_i (i = 1, 2) be the closures of its intersections with the two circular arcs of D̄∖{a, b} (Fig. 2.8). Note that each B_i consists of 0, 1, or 2 circular arcs. We say that a subset β of A is *shielded* from B_j if either B_j is empty or else no point of β can be connected to any point of B_j by a curve (understood here as a closed set) that lies entirely inside D and does not intersect either ab or A."

> **Lemma 2.4.** *If a ∈ B₁ ∪ B₂ (resp. b ∈ B₁ ∪ B₂), let a′ (resp. b′) be the first (resp. last) point of ab ∩ A encountered when traversing the diametrical chord ab from a to b. The points a′ and b′ (which might not exist) subdivide A into a total of one, two, or three connected curves, each of which is shielded from some B_j (not necessarily the same j for all curves). Furthermore, an appropriate B_j can be identified simply on the basis of a, b, c, d, a′, b′.*

Proof summary (p. 500). Assume B₁, B₂ nonempty and A meets ab (else trivial). B₁ ∪ B₂ ∪ A is a simple closed curve bounding a disk-like R ⊂ D. Segments aa′ and bb′ (when defined) lie in R, act as chords, do not cross, and split R into two or three disk-like regions; each such region's boundary meets D̄ in a single connected arc and hence avoids one B_i entirely. Each piece of A∖{a′, b′} lies in one such region, so is shielded from some B_j, determined "by simple examination of the relative order of the points a, b, c, d, a′, b′ around the boundary of R." Depends on: Jordan curve theorem for disks. Constants: none. Used by: Lemma 3.2's basic test (p. 510). Note: the phrase "a, c, b occur in clockwise order" and the role of d are only pinned down by Fig. 2.8; a formalization must fix the exact cyclic configuration of a, c, b, d on D̄. The paper also says the case "where the counterclockwise traversal from c to d avoids both a and b, was eliminated earlier, since it corresponds to a situation where one of the B_i's is empty".

### Lemma 3.1 — p. 505 / PDF p. 21

> **Lemma 3.1.** *It is possible to compute the fusion S of S₁ and S₂ in*
> O((n₁/γ₁ + n₂/γ₂ + 1)(f(γ₂) + log(n₁ + n₂)))
> *time.*

Context (p. 500 / PDF p. 16): C₁, C₂ have n₁, n₂ vertices, C = C₁ ∪ C₂ is a connected vertex-to-vertex piece of P with C₁ ∩ C₂ a vertex; S_i is a γ_i-granular conformal submap of V(C_i), γ₁ ≤ γ₂, in normal form; f is the ray-shooter cost function (p. 501). The fusion is defined on p. 501 (see §3 below).

Proof summary (pp. 505–507 / PDF pp. 21–23). Correctness: the start-up phase (p. 503) establishes the loop invariant (A)+(B) (p. 504). For case (i) of the main loop, invariant (B) is immediate; for (A) the paper proves by contradiction that any a_l (k ≤ l < j) lying outside R must see ∂C₁: otherwise the portion 𝒜 of ∂C₁ from p to a_l, chords pq and a_l q′, and a portion ℬ of ∂C₂ bound a simple polygon (Fig. 3.3); since the submap's dual graph is a tree, a unique exit chord ab of R leads toward R′, and ℬ passes through one of its endpoints a; the first point a′ of ab ∩ 𝒜 sees a and lies in some A_h, k ≤ h ≤ l, and a′ ≠ p because a′ is leaving R locally; so case (ii) would have fired earlier — contradiction. Case (ii): "We omit the proof since it is identical to the previous one, with the role of a_j now played by p′." Termination: cases (i)/(ii) each advance p; the last iteration (case (iii)) is justified by the same argument. Complexity: each test (i) costs O(f(γ₁) + f(γ₂)) = O(f(γ₂)) via the ray-shooters over the ≤ 4 arcs of R plus local shooting in S₁; each test (ii) costs O(f(γ₁)) by shooting from a toward A_j then back from the hit s toward a; each test either advances among the A_i's or reports a new chord, never duplicated, so total O(m f(γ₂)) with m = O(n₁/γ₁ + n₂/γ₂ + 1) by Lemma 2.3; building normal form (sorting chord endpoints by edge name and then by y-coordinate; setting up tree and arc-structures; no tree decomposition yet) costs "Very conservatively" O((n₁/γ₁ + n₂/γ₂ + 1) log(n₁ + n₂)). Depends on: Lemma 2.1 (start-up case 2 and closedness under visibility), Lemma 2.3, the tree structure of submaps (§2.2 / Lemma 2.2), the ray-shooter oracle (i) of p. 501, local shooting (p. 502), double identification (p. 499). Constants: "at most four arcs need to be checked" (conformality).

Remarks after the proof (p. 507–508): (1) chords of S "need not be incident upon any vertex of ∂C, hence the notion of augmented maps and submaps"; (2) the start-up phase "is not strictly required" and the two fusing passes "can be unified into a single one", "albeit at the expense of a slightly more complicated proof of correctness".

### Lemma 3.2 — p. 508 / PDF p. 24

> **Lemma 3.2.** *Given two arcs A₁ and A₂ of the same region of S, assume that they have a pair of mutually visible points, one of which is a vertex of ∂C (meaning that, say, A₁ contains a vertex v which is also a vertex of ∂C and is such that the point of ∂C seen by v lies in A₂). Then we can find a point of A₁ (not necessarily a vertex of ∂C) that sees A₂ in time O(f(γ₂)g(γ₂)(h(γ₂) + log γ₂)).*

Proof summary (pp. 508–510 / PDF pp. 24–26). A₁, A₂ are (sub)arcs of S₁ or S₂ and do not straddle ∂C₁/∂C₂, so local shooting within any region of S still costs O(f(γ₂)) (bounded arcs per region, γ₁ ≤ γ₂, f nondecreasing); thus a single vertex can be tested in O(f(γ₂)). To avoid testing all vertices, invoke the arc-cutter on A₁ to get ≤ g(γ_l) subarcs, each (except ≤ 2 single-edge end pieces, ignored) with a normal-form h(γ_l)-granular conformal submap S_α of V(ᾱ) and its tree decomposition T. Binary search down T: at each node (chord ab of S_α) run a *basic test* — either report that a or b is a point of α seeing A₂, or identify i ∈ {1,2} with α ∩ α_i empty or containing no point that sees A₂ (α₁, α₂ = the two pieces of ∂ᾱ between a and b) — and descend into the other child; at a leaf test the O(h(γ₂)) vertices of its region. Depth O(log γ₂), so O(f(γ₂)(h(γ₂) + log γ₂)) per subarc and O(f(γ₂)g(γ₂)(h(γ₂) + log γ₂)) in all. Soundness of the test: remove ∂ᾱ from the spherical plane; let D be the closure of the large component (must be a disk, "so the interior of ᾱ and, more generally, of C, should be understood as being very small but nonempty"); ∂C ∖ {c, d} gives α and a curve A in D; this is the setting of Lemma 2.4 with α = B₁ ∪ B₂ (Fig. 3.4). Compute a′, b′ by local shooting in O(f(γ₂)); if a (resp. b) ∈ α and a′ (resp. b′) ∈ A₂ we are done; otherwise A₂ lies in one connected piece of A cut at a′, b′, hence by Lemma 2.4 is shielded from some B_j, identified in constant time; "The key observation now is that B_j coincides precisely with one of α ∩ α₁ or α ∩ α₂"; so no point of that piece sees A₂. Depends on: Lemma 2.4, the arc-cutter oracle (ii) of p. 501, normal form (iv) (tree decomposition), local shooting (Lemma 2.1), f, g, h nondecreasing. Constants: g(γ_l) subarcs, ≤ 2 ignored end pieces, O(h(γ₂)) vertices per leaf region ("Since there are only O(h(γ₂)) vertices in the region" — this uses Lemma 2.3's O(γ) edges per region for γ = h(γ_l)).

### Lemma 3.3 — p. 511 / PDF p. 27

> **Lemma 3.3.** *Let A₁, …, A_k be the clockwise circular sequence of arcs around a region of S. If k > 4, then there exist i, j, such that*
> *(i) i − j ≠ −1, 0, 1 (mod k) and*
> *(ii) A_i has a vertex of ∂C that sees A_j (with respect to C).*

Proof summary (p. 511). The region corresponds to a subtree of the (augmented, if S has chords incident upon no vertices of ∂C) visibility tree of C; add the edges connecting it to the rest of the tree; each exit chord is a distinct degree-1 node of this augmented subtree (some possibly zero-length). Take the Steiner minimal tree of these degree-1 nodes, suppress degree-2 nodes, embed it in the plane preserving local orientation, and enclose it by a simple closed curve through the degree-1 nodes (Fig. 3.5); the interior is partitioned into k faces, one per arc A_i. "Because there are at least five degree-1 nodes and the maximum node-degree is 4, it is immediate that at least one edge of the tree must be incident upon two faces associated with A_i and A_j, respectively, where i − j ≠ −1, 0, 1 (mod k). (For a simple proof, try all possible cases with five nodes of degree 1 and observe that the property remains true with the addition of more nodes.)" Only exit chords may fail to touch a vertex of ∂C, so that tree edge is one or several chords of the original nonaugmented V(C) connecting A_i and A_j. Depends on: visibility tree structure (§2.1–2.2), the degree-≤4 property (which rests on the distinct-y assumption, p. 495), §2.2 correspondence region ↔ subtree. Constants: k ≥ 5, degree ≤ 4. The combinatorial core is left as "try all possible cases".

### Lemma 3.4 — p. 512 / PDF p. 28

> **Lemma 3.4.** *The submap S can be made conformal in time*
> O((n₁/γ₁ + n₂/γ₂ + 1) f(γ₂)g(γ₂)(h(γ₂) + log γ₂)).

Proof summary (pp. 508, 511–512). First (p. 508) every region of the fusion S has a bounded number of arcs: arcs of a region split into maximal runs from ∂C₁ or ∂C₂; a run from ∂C_i contains at most four exit chords of S_i (by conformality, since all chords of S between two points of ∂C_i were chords of S_i, except those incident upon a₀ or a_{m+1}), and by Lemma 2.2 there are at most two runs (walking ∂C clockwise from a duplicate of C₁ ∩ C₂ exhausts ∂C₁ then ∂C₂). Then, for every region with more than four arcs, apply Lemma 3.2 to every pair of nonconsecutive arcs until a chord is found and add it; Lemma 3.3 guarantees a chord exists while k > 4; Lemma 3.2 keeps applying "since region arcs can only become smaller". Total arcs O(n₁/γ₁ + n₂/γ₂ + 1) (Lemma 2.3), so the bound follows. Depends on: Lemmas 2.2, 2.3, 3.2, 3.3. Constants: pairs of nonconsecutive arcs among a bounded number, each taking Lemma 3.2 time — the paper does not spell out that only O(1) chord additions per region are needed, but it follows from the bounded number of arcs.

### Lemma 3.5 — p. 512 / PDF p. 28

> **Lemma 3.5.** *Let C₁ and C₂ be two polygonal curves of n₁ and n₂ vertices, respectively, whose union forms a connected vertex-to-vertex piece of the input (simple and nonclosed) polygonal curve P. Suppose that we are given a normal-form γ_i-granular conformal submap of each V(C_i), where γ₁ ≤ γ₂, along with the ray-shooting and arc-cutting oracles necessary for merging. Then, for any γ ≥ γ₂, it is possible to compute a normal-form γ-granular conformal submap of V(C) in time*
> O((n₁/γ₁ + n₂/γ₂ + 1) f(γ₂)g(γ₂)(h(γ₂) + log(n₁ + n₂))).

Derivation (p. 512, §3.3, no proof label). After Lemma 3.4, S is conformal and γ₂-semigranular ("no arc has more than γ₂ edges" — "as observed in the proof of Lemma 3.2"; this is an unproved side remark). Granularity condition (ii) is enforced greedily: for each exit chord in turn, if contracting its tree edge (incident on a node of degree < 3) would not exceed weight γ, remove it (and non-∂C endpoints); this keeps (i) and conformality; "Chords need be processed only once since the removals cannot make any chord removable if it was not already so before." Time linear in the tree size O(n₁/γ₁ + n₂/γ₂ + 1). Normal form incl. tree decomposition: O((n₁/γ₁ + n₂/γ₂ + 1) log(n₁ + n₂)) (the O(m log m + 1) centroid decomposition of p. 496). With "the inconsequential assumption that γ_i = O(n₁ + n₂)", combine Lemmas 3.1 and 3.4. Depends on: Lemmas 3.1, 3.4, §2.3 tree decomposition, §2.4 normal form. The claim "removals cannot make any chord removable if it was not already so" is asserted without proof.

Target oracle costs stated on p. 502 / PDF p. 18: "Specifically, we have f(x) = O(x^{0.74}), g(x) = O(log x), and h(x) = O(x^{0.20})."

### Lemma 3.6 — p. 516 / PDF p. 32

> **Lemma 3.6.** *Let C be a connected vertex-to-vertex piece of the input polygonal curve P and let m be its number of vertices. Let S be a normal-form γ-granular conformal submap of V(C). Then it is possible to preprocess S in O(m(log m)/γ + 1) time so that ray-shooting within S can be done in time O(γ^{1/3} m^{2/3}).*

Derivation (pp. 513–516 / PDF pp. 29–32, §3.4, no proof label; see §3.9 below for the full construction). Build S* (S with the double boundary collapsed), which has μ = O(m/γ + 1) faces (Lemma 2.3) each with O(γ) noncollinear edges; its dual graph G is planar; compute adjacency lists via double identification and sorting in O(μ log m). If μ = 1 shoot naively in O(m). Else apply the Lipton–Tarjan separator [21] recursively down to pieces of ≤ μ^δ nodes; the union D* of separators has |D*| = O(μ^δ) "provided that δ is chosen large enough; for example, δ = 2/3 [22]"; remaining nodes fall in clusters D₁, D₂, … of size ≤ μ^{2/3} not connected except through D*; all in O(μ log μ). Also intersect a vertical line right of all vertices of P with the chords, in O(μ) time. A query: shoot naively in all regions dual to D* (O(γ μ^{2/3})); identify the last region R before the first hit by double identification; if R ∉ D*, the true region R′ is reachable from R avoiding D*, so lies in the same D_i; check all regions of D_i naively (O(γ μ^{2/3})); if no D* region is hit, find D_i by shooting toward the vertical line (O(log μ) binary search). Total O(γ μ^{2/3}) = O(γ^{1/3} m^{2/3}) for μ > 1. Depends on: Lemma 2.3, [21] (separator theorem, linear time), [22] (recursive separator bound), §2.4 double identification, planarity of dual graphs ("It is a classical result of graph theory that G is planar"). Constants: separator (2μ/3, √(8μ)); "at most 3μ − 6" edges.

### Lemma 4.1 — p. 517 / PDF p. 33

Definitions needed (p. 516 / PDF p. 32): n = 2^p + 1; a *chain in grade λ* is a subcurve v_a, …, v_b with a − 1 a multiple of 2^λ and b − a = 2^λ; a submap of V(C), C having m contiguous edges of P, is *canonical* if it is 2^{⌈β log m⌉}-granular, conformal, and in normal form; a canonical submap for a grade-λ chain is 2^{⌈βλ⌉}-granular; β = 1/5; *processing grade λ* = computing a canonical submap for each grade-λ chain and preprocessing it for ray-shooting (Lemma 3.6) with γ = 2^{⌈βλ⌉}.

> **Lemma 4.1.** *Suppose that all grades less than λ have been processed. Then, given any portion D of P of the form v_a, …, v_b, where 2^{λ−1} < b − a ≤ 2^λ, we can compute a canonical submap of V(D) in time proportional to λ²(log λ)2^{λ(1 − β/3 + 4β²/3)}.*

Proof summary (pp. 517–518 / PDF pp. 33–34). In O(λ) time partition D into j ≤ 2λ chains D₁, …, D_j of grades < λ, at most two per grade; canonical submaps S_i exist. Let γ = 2^{⌈βλ⌉}; reset each S_i to granularity γ (§3.3, allowed since canonical granularity grows monotonically with size), at cost proportional to the total number of chords, by Lemma 2.3 on the order of Σ_{0 ≤ k < λ} 2^{k − ⌈βk⌉}, i.e., O(2^{λ(1 − β)}). Merge the S_i pairwise along a perfectly balanced binary tree using Lemma 3.5. Oracles: during any merge each arc has ≤ γ edges, so any subarc α′ splits into a constant number of no-double-back pieces whose portions of P are ≤ 2 single segments and vertex-to-vertex pieces with ≤ 2^{⌈βλ⌉} edges, each partitioned into O(λ) chains of grade ≤ ⌈βλ⌉, whose ray-shooting structures exist (assuming ⌈βλ⌉ < λ, "true for λ large enough"); by Lemma 3.6, shooting toward one such chain (grade μ ≤ ⌈βλ⌉) costs O(2^{⌈βμ⌉/3 + 2μ/3}) = O(2^{β²λ/3 + 2βλ/3}); with O(λ) subarcs,
  f(γ) = λ 2^{β²λ/3 + 2βλ/3},  g(γ) = O(λ),  h(γ) ≤ 2^{⌈β⌈βλ⌉⌉},
where γ = 2^{⌈βλ⌉} ("We verify that all the requirements of the arc-cutting oracle are satisfied by this decomposition" — no details). By Lemma 3.5 a merge of m total vertices costs at most proportional to λ²(m/2^{βλ})2^{β²λ/3 + 2βλ/3}(2^{β²λ} + log m); O(log λ) levels each with b − a ≤ 2^λ edges, so the total is λ²(log λ)2^{λ − βλ/3 + 4β²λ/3}; the reset cost O(2^{λ(1−β)}) is dominated. Depends on: Lemmas 2.3, 3.5, 3.6, §3.3 (granularity reset), induction over grades. Constants: β = 1/5, exponent 1 − β/3 + 4β²/3 = 74/75.

Consequence (p. 518, unnumbered): processing grade λ costs at most proportional to nλ²(log λ)2^{βλ(4β/3 − 1/3)} + nλ2^{−βλ}; with β = 1/5, "preprocessing grade λ takes O(n2^{−λ/76}) time, therefore processing all p + 1 grades, and thereby completing the up-phase, takes linear time." (Exponent check: β(4β/3 − 1/3) = −1/75; the λ² log λ factor is absorbed by relaxing to −1/76.)

### Lemma 4.2 — p. 518 / PDF p. 34

> **Lemma 4.2.** *Let λ be any positive grade and let C be an arbitrary chain in any grade l ≥ λ. If a 2^{⌈βλ⌉}-granular conformal submap of V(C) is available in normal form, then it is possible to compute V(C) in time at most (c − 1/λ)2^l, where c is some constant large enough.*

Proof summary (pp. 518–520 / PDF pp. 34–36). Induction on λ. Base: λ constant — regions of S have bounded size, "the missing chords can be provided in constant time per region". Step (λ large): for each region R of S, by conformality the arcs of R partition into a constant number of single edges and vertex-to-vertex pieces of ∂C with ≤ 2^{⌈βλ⌉} edges; Lemma 4.1 gives a canonical submap for each piece in time ∝ λ²(log λ)2^{βλ(1 − β/3 + 4β²/3)}; each has granularity ≤ 2^{⌈β⌈βλ⌉⌉}; merge them (constant number of merges, two-by-two as in Lemma 4.1) into a normal-form 2^{⌈β⌈βλ⌉⌉}-granular conformal submap of V(R*), where R* is the boundary of R minus a vertex (to make it nonclosed), regarded "as a standard polygonal curve and not as part of a double boundary". Subtlety (pp. 519–520, Fig. 4.1): exit chords a₁b₁, a₂b₂ of R are temporarily treated as input edges (so they cannot be removed during merges), with canonical submaps T₁, T₂ for the 3-edge curves a′₁a₁b₁b′₁ and a′₂a₂b₂b′₂ "computed directly (tilting the edges a₁b₁ and a₂b₂ symbolically ...)"; merge S₁ with T₁, then S₂, then T₂; after reinterpreting a₁b₁, a₂b₂ as chords, conformality may fail and §3.2 is re-applied to affected regions; "all the required oracles are still available". Cost of all V(R*)'s: ∝ 2^l λ²(log λ)2^{β²λ(4β/3 − 1/3)}. Extract exit chords lying entirely within each R (both endpoints on R's arcs in the double-boundary sense) to get a refinement S* of S, a 2^{⌈β⌈βλ⌉⌉}-semigranular conformal submap of V(C); enforce granularity (ii) in time linear in the number of exit chords (§3.3). Since ⌈βλ⌉ ≤ λ − 1 for λ large, apply the induction hypothesis: V(C) in ≤ (c − 1/(λ − 1))2^l. Total ≤ a2^l λ²(log λ)2^{β²λ(4β/3 − 1/3)} + (c − 1/(λ−1))2^l, which with β = 1/5 is a2^l λ²(log λ)2^{−λ/375} + (c − 1/(λ−1))2^l ≤ (c − 1/λ)2^l for λ large enough. Depends on: Lemma 4.1, Lemma 3.5, §3.2, §3.3, up-phase structures, conformality. Constants: c, a unspecified; β = 1/5 gives exponent −1/375. Note the induction variable is λ (granularity grade), with the chain grade l fixed; the telescoping −1/λ term absorbs the 2^{−λ/375} overhead only for "λ large enough", with small λ handled by the base case and by choosing c large.

### Theorem 4.3 — p. 521 / PDF p. 37

Preceding sentences (p. 520–521): "During the up-phase we built a normal-form 2^{⌈βp⌉}-granular conformal submap of V(P) in linear time. By Lemma 4.2, therefore, V(P) can be obtained also in linear time. As demonstrated in [6] and [11], a triangulation can be easily derived from the visibility map in linear time, so our main goal has been reached."

> **Theorem 4.3.** *It is possible to compute the visibility map of a simple polygonal curve, and, hence, a triangulation of a simple polygon, in linear time.*

No separate proof is given; the theorem is the conjunction of (a) up-phase linear (p. 518), (b) Lemma 4.2 applied with λ = l = p to the whole curve P (the paper writes 2^{⌈βp⌉}-granular; V(P) then costs ≤ (c − 1/p)2^p = O(n)), and (c) the visibility-map-to-triangulation reduction cited to [6] and [11].

---

## 3. Key definitions (quoted where feasible)

### 3.1 Spherical plane and orientation — p. 489 / PDF p. 5

"We simplify all that by defining our ambient space to be the *spherical plane*: this is the product space [−∞, +∞]² with the following identification rules:
 (i) (−∞, y) = (+∞, y),
 (ii) (x, −∞) = (−x, −∞),
 (iii) (x, +∞) = (−x, +∞),
for all x, y ∈ [−∞, +∞]. The spherical plane is homeomorphic to a 2-sphere, so we now have the nicest Jordan curve theorem of all: the removal of any simple closed curve creates two open disks."

Orientation: "If we fix an orientation of the spherical plane, the boundary of any region homeomorphic to a disk, being of codimension 1, has an induced orientation, called *clockwise*; the reverse orientation is called *counterclockwise*. Conversely, given a Jordan curve, a clockwise tour of the curve refers to the orientation induced by one of the two homeomorphic disks that it bounds. Unless one of these disks is already understood, we choose one unambiguously by fixing a reference point somewhere in the plane and looking at the unique disk that does not contain it. … From now on, we assume that the reference point is at (0, +∞)."

Motivation given (p. 489): the cylindrical plane of [20] has three types of complementary regions ("(1) an open disk, (2) a cylinder S¹ × (0, +∞), or (3) a perforated cylinder"); "By sticking to topological considerations as much as possible, proofs become much simpler, provided, of course, that the ambient space has the 'right' topology."

### 3.2 Polygonal curve, chain, subchain

* "Given a simple (nonclosed) polygonal curve C with vertices v₁, …, v_n" (p. 489 / PDF p. 5).
* "Let P be the input polygonal curve (the one whose visibility map is sought) and let C be the subchain of P whose visibility map (or submap) we wish to represent. We assume that P is nonclosed" (p. 497 / PDF p. 13).
* "Let C₁ and C₂ be two polygonal curves of n₁ and n₂ vertices respectively, whose union C forms a connected vertex-to-vertex piece of the input (simple and nonclosed) polygonal curve P; we assume that C₁ ∩ C₂ is a vertex of P." (p. 500 / PDF p. 16).
* Chains and grades (p. 516 / PDF p. 32): "Let P be a simple nonclosed polygonal curve with n vertices v₁, …, v_n. By padding the curve with additional vertices, if necessary, we can assume that n = 2^p + 1. Any subcurve of P of the form v_a, …, v_b, where a − 1 is a multiple of 2^λ and b − a = 2^λ is called a *chain in grade λ*. Obviously, (i) a grade-λ chain has 2^λ + 1 vertices, (ii) there are 2^{p−λ} chains in grade λ, and (iii) there are p + 1 grades: 0, 1, …, p."
* Vertex-to-vertex subchains vs. pieces stopping mid-edge: arc-cutter condition (3), p. 501 (see §3.8).

### 3.3 Visibility map, chords, null chords, wrap-around, double boundary — pp. 489–491 / PDF pp. 5–7

"Given a simple (nonclosed) polygonal curve C with vertices v₁, …, v_n, we define the *visibility map* of C, denoted V(C), as the planar subdivision formed by extending two horizontal segments from each vertex v_i, one in each direction. Each segment, which we call a *chord*, is extended until it meets another point of C. If it were to go to infinity in the Cartesian plane, then it would actually wrap around in the spherical plane until it hits C again. Adding chords to C subdivides the spherical plane into *regions*: triangles or trapezoids with two horizontal segments and two nonhorizontal segments, all of which are possibly divided into several collinear edges (Fig. 2.1)."

Double boundary (p. 490): "In order to distinguish between the two sides of an edge, we give each edge of C an infinitesimal width so as to make the curve C into a very thin simple polygon. … The boundary of that polygon is called the *double boundary* of C and is denoted ∂C. By abuse of terminology we refer to the two sides of the double boundary as one would speak of the left and right sides of a snake; of course, this is meaningful geometrically but not topologically. Each vertex of C that is not a local extremum in the y-direction gives rise to two *companion* vertices in ∂C, one on each side of the curve (Fig. 2.2.1). In this way, each vertex is incident upon exactly one chord (possibly the same chord for the two companions). But what about local extrema? For each such vertex of C, if it is not one of the two endpoints, we create a total of four vertices in ∂C (Fig. 2.2.2): two companion pairs of duplicate vertices; one pair on each side of ∂C. The duplicate vertices in a given pair are next to each other along ∂C. By convention, we say that one of these pairs, the one on the 'inside' of the turn, gives rise to a chord of null length. Finally, as shown in Fig. 2.2.3, for each endpoint of C we create two companion vertices; these can also be called duplicates since they are next to each other as well as on both sides of ∂C. … We have now ensured that each vertex of ∂C is incident upon exactly one chord of the visibility map. Therefore, any vertex—and actually also any point—of ∂C has a unique horizontal 'chord direction' (left or right) assigned to it. Roughly speaking, this direction points to the left of an observer walking clockwise around ∂C." (pp. 490–491)

Visibility (p. 491): "If a chord of V(C) has p and q as endpoints, we say that p and q *see* each other with respect to C, or simply, see each other, when C is understood. Equivalently, we say that p and q are *mutually visible*. More generally, if p and q are two points (not necessarily vertices) of ∂C with the same y-coordinates, we say that p and q see each other with respect to C if one of the two (relatively open) segments joining p and q lies completely outside of C (regarded as a thin simple polygon). By extension the segment pq is also called a chord."

Canonical vertex enumeration and visibility tree (p. 492): "The circular sequence of chord endpoins *[sic]* in V(C) encountered during a clockwise traversal of ∂C is called the *canonical vertex enumeration* of V(C)"; "note that null-length chords create empty regions"; "It is easy to see that the dual graph of the subdivision is a tree, naturally called the *visibility tree* of C. This graph is defined by associating a distinct node with each region (empty or nonempty) of the visibility map and connecting any pair of nodes whose corresponding regions share a common chord. Note that this also includes null-length chords." A combinatorial proof follows on p. 492 (two cases: a, b not duplicates → use Lemma 2.1; a, b duplicates → zero-length chord isolates an empty region, or a is the highest/lowest point of ∂C).

### 3.4 Augmented maps, chord removal, submaps, arcs, exit chords, weight — pp. 493–495 / PDF pp. 9–11

Augmented map (p. 493): "we wish to prepare for the possibility that V(C) has been augmented with some additional chords … these new chords cannot connect vertices of ∂C (since all have been used up) but rather arbitrary points on the curve. … So, from now on, let us treat V(C) either in its original state or in some augmented form."

Chord removal (p. 493): "A chord has two endpoints; none, one, or two of which are vertices of ∂C. So, the removal of a chord entails removing not only the chord itself but also those endpoints that are not vertices of ∂C, and glueing back ∂C at those points. This cleanup operation is meant to prevent the presence of vertices stranded in the middle of an edge of ∂C: in other words, any vertex that is not a vertex of ∂C must be the endpoint of a nonremoved chord."

Submap, arcs, exit chords (p. 493): "Removing one or several chords (of zero or nonzero length) from a map produces a polygonal subdivision of the spherical plane, called a *submap* of V(C) (Fig. 2.4). The boundary of a nonempty region of the submap is an oriented circular sequence of horizontal segments, called *exit chords*, alternating with pieces of ∂C and not of C. … Note that some arcs may be of zero length, as is the case in the region labeled V. As illustrated in Fig. 2.4, a clockwise traversal of ∂C induces a traversal of the boundary of each region of the submap which is counterclockwise with respect to the orientation of the region." (The term *arc* for "pieces of ∂C" is introduced by usage here and in Lemma 2.2.)

Canonical enumerations of a submap (p. 494): "An important requirement is that a vertex enumeration of a submap should list *only* the endpoints of actual exit chords and thus might skip over many vertices of ∂C. In this way, canonical enumerations of any type take time proportional to the number of regions and not to the number of vertices (which might be much higher)."

Weight (p. 494): "We define the *weight* of a region as 0 if the region is empty, or else as the maximum number of nonnull length edges in any of its arcs. … Although weights count only edges of nonzero length, chords of zero length (if any) are taken into account inasmuch as they separate arcs. In other words, an arc never contains any chord, whether that chord be of nonzero length or not. Of course, once removed, a chord of zero length ceases to separate any arcs." And (p. 495): "a region may have a very small weight because its arcs are all small; but this does not prevent any one of these arcs from having a huge number of vertices *on the other side* of the double boundary."

Tree of the submap (p. 495): "Combinatorially, a region corresponds to a subtree of the visibility tree of C. The dual graph of a submap is obtained by contracting the edges of the visibility tree that correspond to the removed chords (Fig. 2.6). Being derived from the visibility tree by graph-minor operations, the dual graph of a submap is itself a tree (as was clear in the proof of Lemma 2.2), which we simply call the *tree of the submap*. … The *weight* of a node naturally refers to the weight of its corresponding region."

### 3.5 Conformality, tree decomposition, granularity — pp. 495–496 / PDF pp. 11–12

Conformal (p. 495): "Since no two distinct vertices of C have the same y-coordinate, the degree of any node in a visibility tree cannot exceed 4. We should not expect this to be always true of submap trees, however, so we distinguish the trees of *conformal submaps* as those with node-degree at most 4." (Intro, p. 488: "'conformal' actually means degree at most 4.")

Tree decomposition (pp. 495–496): "By analogy with the polygon-cutting theorem [4] we can decompose a conformal submap in an hierarchical manner. The idea is to pick the centroid of the submap's tree and observe that there exists at least one incident edge whose removal leaves two subtrees, each with a number of edges at most three-quarters the original number. Associating the removed edge with the root of a binary tree and recursing in this fashion with respect to the root's two children provides a *tree decomposition* of the submap. The tree has depth logarithmic in the number of regions (which is the number of chords plus one). The internal nodes (resp. leaves) are in bijection with the exit chords (resp. regions) of the submap." Cost: "a simple O(m log m + 1)-time algorithm for computing the tree decomposition of a submap of m regions. … Optimal methods exist but they are all fairly complicated and unnecessary for our purposes [3], [14]." (Note the three-quarters claim relies on degree ≤ 4: at a centroid of a degree-≤4 tree some incident edge leaves ≥ 1/4 of the edges on its far side.)

γ-granular (p. 496): "We say that a submap is *γ-granular* if
 (i) every node of its tree has weight at most γ and
 (ii) contracting any edge incident upon at least one node of degree less than 3 produces a new node whose weight exceeds γ.
Note that this weight might be less than the added weight of the two nodes of the contracted edge. This is either because the arcs incident upon the chord removed did not determine the weights, or more interestingly, because one or both endpoints of the chord might not be vertices of ∂C and might thus disappear. If only condition (i) holds, then the submap is *γ-semigranular*. Adding condition (ii) makes the semigranularity *maximal* in some sense. Finally, by default, if (i) holds but the submap has no exit chord, it is still said to be γ-granular."

Canonical submap (p. 516): "given a curve C consisting of m contiguous edges of P, we say that a submap of V(C) is *canonical* if it is 2^{⌈β log m⌉}-granular, conformal, and represented in normal form."

### 3.6 Normal form (§2.4) — pp. 497–499 / PDF pp. 13–15

Arc-structure (p. 497): "A visibility submap of V(C) is represented by its own data structure: arcs are encoded by pointing directly into the input table. More precisely, each arc is represented by a separate *arc-structure*. Null-length arcs can be represented explicitly so let us assume that the arc has nonzero length. Let e₁, …, e_t be the edges of an arc in clockwise order along the double boundary, where e₁ and e_t are the edges adjacent to the two chords connected by the arc. If t = 1, then the arc-structure consists of a single pointer into the input table to the edge e of P that contains e₁. Since e₁ is an edge of the double boundary, we also need to indicate by a flag which side of e is to be understood. We do not need to record the endpoints of the arc because chords take care of that. If t > 1, we store the same information as above but now with respect to both e₁ and e_t in that order."

Normal form (p. 498): "We say that a submap (or map) is given in *normal form* if the following information is provided:
 (i) The tree of the submap (or map) is represented in standard edge/node adjacency fashion.
 (ii) Each edge of the tree contains a record describing the corresponding chord as well as pointers to the arc-structures of the two, three, or four arcs adjacent to it. Conversely, each arc-structure has a pointer to the node of the tree whose corresponding region is incident upon the arc in question.
 (iii) The arc-structures are stored in a table (the *arc-sequence table*) in the order corresponding to a canonical traversal of the double boundary ∂C. Also, the endpoints of C are identified by appropriate pointers into the input table as well as by pointers to the arc-structures whose corresponding arcs pass through the endpoints.
 (iv) If the submap is conformal, then its tree decomposition should be available."

Rationale (p. 498): storage "proportional not to the number of edges in the submap but rather to the number of regions"; "we need to encode a collection of submaps whose number of *distinct* features is only O(n), but whose combined size, counting redundancy, is Θ(n log n)."

Double-backing (p. 498): "Note that caution must be used since an arc might wrap around both sides of ∂C, something we call *double-backing*. This can be detected when we traverse the arc as soon as we reach an edge of P incident upon an endpoint of C."

Double identification (pp. 498–499): given an edge e of C and a point q on it, find the arc-structures of all arcs passing through q ("at most two distinct arcs" if q is not a chord endpoint, "Otherwise, there are at most six of them, two of which are of zero length"); done by binary search in the arc-sequence table (split into two linear sequences at the endpoints of C) on the edge name, then on the y-coordinate of q; "The total running time is logarithmic in the number of arcs. … we call it the *double identification* of a point of C."

Limitation (p. 499): "we do not keep adjacency information between regions and edges (except for chords). More important yet, we do not provide an explicit correspondence between the features on the two sides of an edge of C. For reasons which will become clear later, it would be a very bad idea to try to do so."

### 3.7 Merging, fusion, local shooting, loop invariant (§3, §3.1) — pp. 500–505 / PDF pp. 16–21

Merge (p. 500): "Let S_i (i = 1, 2) be a γ_i-granular conformal submap of V(C_i), with γ₁ ≤ γ₂. Given any integer γ ≥ γ₂, to *merge* S₁ and S₂ (where γ is understood) means to compute a normal-form γ-granular conformal submap of V(C)."

Three stages (p. 501): "First we find which points of ∂C can be seen by the endpoints of the exit chords of S_i (i = 1, 2) and by the companion vertices resulting from the duplication of C₁ ∩ C₂; this gives us chords which we use to create a submap S of V(C), called the *fusion* of S₁ and S₂ (Section 3.1). In the second stage we ensure that the submap is conformal, which might involve adding new chords to cut up regions with more than four arcs. … (Section 3.2). In the third stage, finally, we bring the submap S to the desired granularity by removing chords if necessary (Section 3.3)."

ᾱ notation (p. 501): "we introduce the notation ᾱ to refer to the portion of C to which an arc α of ∂C corresponds. Recall that an arc may double-back around an endpoint of C, so ᾱ may not always be as 'long' as α."

Fusing S₁ into S₂ (p. 502): "determining the points of ∂C that are seen by the endpoints of the exit chords of S₁ and by the companion vertices resulting from the duplication of C₁ ∩ C₂." a₀ and a_{m+1} = the companion vertices from the duplication of C₁ ∩ C₂ in ∂C₁; a₁, …, a_m = canonical vertex enumeration of S₁; if a₀, a_{m+1} are not already in the sequence they are added.

Local shooting (p. 502): "Given any point p of ∂C_i and the arc to which it belongs (specified by its arc-structure), we can determine which point of ∂C_i it sees (with respect to C_i) in O(f(γ_i)) time. This operation is called *local shooting*. … If not, then p belongs to a unique region of S_i, … and the point of ∂C_i that it sees lies on one of the region's arcs. This is because regions are closed under visibility, which is a corollary of Lemma 2.1. Using the appropriate ray-shooters, we can find that point by checking each arc in turn and finding the nearest hit. The claim on the time follows from the conformality of S_i, which ensures that at most four arcs need to be checked." Extended (p. 503) to any point of the spherical plane given a direction and its region.

Loop invariant (p. 504): "A. The points of ∂C that are seen by the exit chord endpoints of S₁ on the portion of ∂C₁ running clockwise from a₀ to the point p in its current position have all been determined already. B. The point q of ∂C that is seen by p belongs to ∂C₂ and the chord pq lies in the region of S₂ called *current*. If p lies on a chord between two regions of S₂, then the current region should be the one that we enter as we locally leave p clockwise around ∂C₁."

Main loop (p. 504): A_i = oriented arc of S₁ from a_{i−1} to a_i; A_k the arc containing p with p ≠ a_k; R = current region; iterate j = k, k+1, … until "(i) a_j lies in R and the point of ∂C that a_j sees belongs to ∂C₂ (Figure 3.2.1), or (ii) the previous condition (i) does not hold, but R has at least one exit chord such that the point of ∂C seen by one of its endpoints belongs to A_j but strictly follows p (Fig. 3.2.2), or (iii) j = m + 2." Actions on pp. 504–505 (case (i): record, declare a_k..a_{j−1} see ∂C₁, set p = a_j; case (ii): among candidate endpoints pick the one seeing the point p′ last encountered clockwise from p, declare a_k..a_{j−1} see ∂C₁, set p = p′, update current region; case (iii): stop, declare a_k..a_{m+1} see ∂C₁ unless k = m + 2).

Technicality (p. 503): "Technically, it is not quite true that a₀ is always a point of ∂C₂. It coincides with one most often, but when it sits at a local extremum (in the y-direction) it is not one because of duplication. What is true, however, is that when c₀ cannot see a point of ∂C₂, an infinitesimal deformation of ∂C₂ locally around a₀ can make c₀ see one. This is a minor technicality which will not affect the remainder of the fusion algorithm, so for simplicity we still go on saying that c₀ sees a point of ∂C₂ with respect to C." Tie-breaking when a₀c₀ lies on an exit chord of S₂ (p. 504): "We break ties by electing the region that we locally enter as we leave p in a clockwise traversal of ∂C₁."

### 3.8 The two oracles (ray-shooter and arc-cutter) — p. 501 / PDF p. 17 (quoted)

"We assume that each S_i is given in normal form and that the following set of primitives is available. For each region arc α of S_i (i = 1, 2) specified by a pointer to its arc-structure:

 (i) There exists a *ray-shooter* which, given any point p along with a horizontal direction (left or right) and any subarc α′ of α specified by its two endpoints (along with two pointers to the input table to indicate the names of the edges of P that contain these two endpoints as well as two flags indicating which side of ∂P is to be understood), reports the single point of α′ (if any) that a ray of light shot from p in the given direction would hit in the absence of any obstacle except α′. In addition to the point hit, the report should also include the name of the edge of P that contains it. The report should take O(f(γ_i)) time, where f is a nondecreasing function.

 (ii) There exists an *arc-cutter* which, in O(g(γ_i)) time, subdivides the subarc α′ into at most g(γ_i) subarcs α₁, α₂, …, such that (1) each α_j is specified by its two endpoints and a pair of pointers into the input table to indicate which edges of P contain these endpoints; the pair should be ordered to reflect a clockwise traversal along ∂P and two flags should be included to indicate on which sides of ∂P these endpoints fall; (2) the relative interior of no α_j should contain a point of ∂C_i that corresponds to an endpoint of C_i, that is, each subarc must lie entirely on one side of ∂C (no double-backing); and (3) except for ᾱ₁ and ᾱ₂ (in the case where these are single-edge pieces attached to the points of C corresponding to the endpoints of α′), all the ᾱ_j's are vertex-to-vertex subchains of C_i (i.e., they do not stop in the middle of an edge) and, for each of them, an h(γ_i)-granular conformal submap of V(ᾱ_j) is available in normal form. Again, g and h are assumed to be nondecreasing functions."

Merge cost given these oracles (p. 502): O((n₁/γ₁ + n₂/γ₂ + 1) f(γ₂)g(γ₂)(h(γ₂) + log(n₁ + n₂))); achieved values f(x) = O(x^{0.74}), g(x) = O(log x), h(x) = O(x^{0.20}). Realization in the up-phase (p. 517): f(γ) = λ2^{β²λ/3 + 2βλ/3}, g(γ) = O(λ), h(γ) ≤ 2^{⌈β⌈βλ⌉⌉}, with γ = 2^{⌈βλ⌉}. The arc-cutter "is implemented by using the divide-and-conquer structure of the up-phase" (p. 513): a subarc's underlying portion of P decomposes into ≤ 2 single segments plus O(λ) chains of grade ≤ ⌈βλ⌉ (p. 517).

### 3.9 Ray-shooting oracle via planar separators (§3.4, Lemma 3.6) — pp. 512–516 / PDF pp. 28–32

Why not point location (p. 513): "traditional methods, e.g., [9] and [19], are inadequate for several reasons, the most crucial of which is their inability to support merging in sublinear time."

S* (p. 513): "We define S* to be the planar subdivision obtained by taking S and making every vertex (vertices of ∂C and chord endpoints) a vertex on *both* sides of the double boundary, whose thickness is now null. As a result, the edges of S* might be smaller than those of S but, unlike in S, no edge of S* is of zero length (zero-length edges are now 'contracted' into vertices). More important, each face of S* coincides exactly with a distinct region of S, except for the fact that it might have many more vertices incident upon it. … Note also that the correspondence face/region is not surjective because empty regions have no associated faces." Properties: "(i) From Lemma 2.3 we know that it has O(m/γ + 1) faces … (ii) Although a given face might be very complex (i.e., incident upon many edges) its number of noncollinear edges is small, i.e., O(γ)."

Dual graph G (p. 514): nodes = faces of S*, edges between distinct faces sharing a common edge; "It is a classical result of graph theory that G is planar." Adjacencies: shared chord (from S) or a chord endpoint abutting on a nonnull arc of the other region (by double identification + sorting along C, O(μ log m), μ = O(m/γ + 1) nodes).

Separator (p. 514, quoted): "The planarity of G works wonders for us. The first payoff is that the number of edges is at most 3μ − 6. The second reward is that we can apply the linear-time algorithm of Lipton and Tarjan [21] to find a good separator. This partitions the nodes of G into three subsets A, B, D, such that (i) no edge joins a node of A with a node of B, (ii) neither A nor B contains more than 2μ/3 nodes, and (iii) D contains at most √(8μ) nodes. … We repeat the procedure over with respect to each of G_A and G_B, and iterate in this fashion until none of the graphs have more than μ^δ nodes, for some fixed δ (0 < δ < 1). Let D* be the set of all separators, i.e., the union of all the D's. We easily verify that |D*| = O(μ^δ), provided that δ is chosen large enough; for example, δ = 2/3 [22]. In O(μ log μ) time we can compute D* and partition the remaining nodes into subsets D₁, D₂, etc., each of size at most μ^{2/3}, such that no path of G can join two nodes in distinct subsets without passing through a node of D*."

Vertical line (p. 514): "Take a vertical line passing to the right of all the vertices of P, and intersect it with the chords of the regions in S. This breaks up the line into segments, every one of which falls entirely within some region; … Since the regions cut correspond to nodes of G lying on a path, sorting the intersections comes for free, and all the work can be done in O(μ) time." (In the spherical plane this line is the identified line x = ±∞; the paper does not comment on this.)

Query algorithm (pp. 514–515): shoot naively in regions dual to D* (O(γ) edges each); let R be the last region traversed before the first hit (found by "double identification, followed by checking the local orientation of the hit"); if R is dual to a node of D*, done; else let R′ be the region containing the true hit; R and R′ are joined by a horizontal segment avoiding D*-regions, so both lie in one D_i; check all regions of D_i naively in O(γμ^{2/3}); if no D* region is hit at all, shoot toward the vertical line, binary search O(log μ) to find the D_i. "We conclude that ray-shooting can be done in O(m) time if μ = 1, and O(γμ^{2/3}) time if μ > 1, after O(μ log m) preprocessing. Since μ = O(m/γ + 1), we have:" Lemma 3.6.

### 3.10 Up-phase and down-phase (§4) — pp. 516–521 / PDF pp. 32–37

Overview (p. 516): "We begin our work bottom-up, computing conformal submaps of granularity roughly m^β, where m is the size of the underlying curve and β is some small enough positive constant; we set β = 1/5, but to make the complexity analysis more explicit we leave β as a parameter in most of the calculations. We pursue the computation until the submap for the whole polygon has been obtained, which completes the *up-phase*. Then we reverse the process and work top-down until the submap has been completely refined into its full-fledged visibility map. The down-phase does not work by calling the visibility algorithm recursively on the regions of the top submap, but rather it uses data structures left behind during the top-phase *[sic]* (the submaps for the chains and their ray-shooting structures) to speed up the refinement process."

Up-phase (p. 516): "For λ = 0, 1, …, p, in that order, we *process* grade λ, which means: (i) We compute a canonical submap of V(C) for each chain C in that grade. (ii) We preprocess each canonical submap for ray-shooting along the lines of Lemma 3.6, setting γ to the value 2^{⌈βλ⌉}. This work can be done naively for the early grades, so let us pick up the action at a grade λ larger than some appropriate constant, assuming that all grades less than λ have been processed already."

Down-phase (p. 518): "Now that we have canonical submaps for each chain in each grade, along with their oracle structures and tree decompositions, we are ready to refine the canonical submap of V(P). This is done incrementally by going down the tree." Key: Lemma 4.2.

Introduction's description (pp. 486–487): up-phase "goes through an up-phase of log n stages, each involving the merging of maps obtained at the previous stage. The novelty … is to use only coarse samples of the visibility maps during the merges"; down-phase: "To refine a submap we go down through stages in reverse (a *down-phase*): each transition refines the submap incrementally, until we get back to the first stage, at which point the full visibility map emerges at last."

### 3.11 Visibility map → triangulation

* p. 486 / PDF p. 2: "As was observed in [6] and [11] a triangulation of a polygon can be derived in linear time from its horizontal *visibility map*, sometimes referred to in the literature as trapezoidal decomposition: this is the partition of the polygon obtained by drawing horizontal chords from the vertices."
* p. 487 / PDF p. 3: "After this is done, it takes only linear time to compute a triangulation."
* p. 521 / PDF p. 37: "As demonstrated in [6] and [11], a triangulation can be easily derived from the visibility map in linear time, so our main goal has been reached."

References: **[6]** Chazelle–Incerpi 1984 and **[11]** Fournier–Montuno 1984. No algorithm is given in the paper; note that the paper's V(C) is for a *nonclosed* curve with chords on both sides, wrapping through infinity, whereas the standard reduction takes the trapezoidation of the *interior* of a closed polygon; the bridging step (puncturing a hole, p. 497, then restricting to interior chords) is not described.

---

## 4. Bibliography (exactly as printed, pp. 523–524 / PDF pp. 39–40) with usage

1. A. Aggarwal and J. Wein, Computational Geometry, Technical Report MIT/LCS/RSS 3, MIT, Cambridge, MA, August 1988. — Cited p. 521 only as a pointer to applications of triangulation.
2. B. G. Baumgart, A polyhedron representation for computer vision, *Proc. 1975 National Comput. Conf.*, AFIPS Conference Proceedings, Vol. 44, AFIPS Press, Montvale, NJ (1975), pp. 589–596. — p. 499: a standard planar-subdivision representation, contrasted with normal form.
3. H. Booth, Some fast Algorithms on Graphs and Trees, Ph.D. Thesis, Technical Report CS-TR-296-60, Princeton University, Princeton, NJ, 1990. — p. 488 and p. 496: optimal (but unnecessary) algorithms for hierarchical/centroid tree decompositions.
4. B. Chazelle, A theorem on polygon cutting with applications, *Proc. 23rd Ann. IEEE Symp. on Found. of Comput. Sci.* (1982), pp. 339–349. — The polygon-cutting theorem: pp. 485–486, 488 (balancing scheme, analogy with centroid theorem), p. 495 (analogy for the tree decomposition of conformal submaps).
5. B. Chazelle and L. J. Guibas, Visibility and intersection problems in plane geometry, *Discrete Comput. Geom.* 4 (1989), 551–581. — p. 485 (triangulation as preprocessing), p. 488 (hierarchical polygon decomposition idea).
6. B. Chazelle and J. Incerpi, Triangulation and shape-complexity, *ACM Trans. Graphics* 3 (1984), 135–152. — pp. 486, 488–489 (O(n log n) mergesort-like visibility-map algorithm that this paper extends; chord-extension convention), p. 486 and p. 521 (visibility map → triangulation in linear time), p. 486 (restricted classes).
7. K. Clarkson, R. E. Tarjan, and C. J. Van Wyk, A fast Las Vegas algorithm for triangulating a simple polygon, *Discrete Comput. Geom.* 4 (1989), 423–432. — pp. 485, 522: prior randomized O(n log* n) algorithm; open problem on simple randomized optimal algorithms.
8. D. P. Dobkin, D. L. Souvaine, and C. J. Van Wyk, Decomposition and intersection of simple splinegons, *Algorithmica* 3 (1988), 473–485. — p. 521: reduction of polygon-intersection testing to simplicity testing.
9. H. Edelsbrunner, L. J. Guibas, and J. Stolfi, Optimal point location in a monotone subdivision, *SIAM J. Comput.* 15 (1986), 317–340. — p. 513 (point location inadequate for merging), p. 521 (application: linear preprocessing for point location).
10. H. Edelsbrunner and E. P. Mücke, Simulation of simplicity: a technique to cope with degenerate cases in geometric algorithms, *Proc. 4th Ann. ACM Symp. Comput. Geom.* (1988), pp. 118–133. — p. 488: symbolic perturbation to remove the equal-y-coordinate assumption.
11. A. Fournier and D. Y. Montuno, Triangulating simple polygons and equivalent problems, *ACM Trans. Graphics* 3 (1984), 153–174. — pp. 486, 521: visibility map (trapezoidation) → triangulation in linear time; p. 486 restricted classes.
12. M. R. Garey, D. S. Johnson, F. P. Preparata, and R. E. Tarjan, Triangulating a simple polygon, *Inform. Process. Lett.* 7 (1978), 175–180. — p. 485: the classical O(n log n) algorithm.
13. L. J. Guibas and J. Hershberger, Optimal shortest path queries in a simple polygon, *J. Comput. System Sci.* 32 (1989), 126–152. — p. 521: application pointer.
14. L. J. Guibas, J. Hershberger, D. Leven, M. Sharir, and R. E. Tarjan, Linear time algorithms for visibility and shortest path problems inside triangulated simple polygons, *Algorithmica* 2 (1987), 209–233. — p. 485 (motivation), p. 488 and p. 496 (optimal tree/polygon decomposition algorithms), p. 521 (application).
15. L. J. Guibas and J. Stolfi, Primitives for the manipulation of general subdivisions and the computation of Voronoi diagrams, *ACM Trans. Graphics* 4 (1985), 75–123. — p. 499: standard planar-subdivision representation (quad-edge), contrasted with normal form.
16. J. Hershberger, Finding the visibility graph of a simple polygon in time proportional to its size, *Algorithmica* 4 (1989), 141–155. — p. 521: application pointer.
17. S. Hertel and K. Mehlhorn, Fast triangulation of a simple polygon, *Proc. Conf. Found. Comput. Theory*, Lecture Notes on Computer Science, Vol. 158, Springer-Verlag, Berlin (1983), pp. 207–218. — p. 486: restricted-class / quasi-linear triangulation.
18. K. Hoffman, K. Mehlhorn, P. Rosenstiehl, and R. E. Tarjan, Sorting Jordan sequences in linear time using level-linked search trees, *Inform. and Control* 68 (1986), 170–184. — p. 494 (parenthesis-system analogy in the proof of Lemma 2.2), pp. 521–522 (Jordan sorting application and on-line open problem).
19. D. G. Kirkpatrick, Optimal search in planar subdivisions, *SIAM J. Comput.* 12 (1983), 28–35. — p. 513 (point location inadequate), p. 521 (application).
20. D. G. Kirkpatrick, M. M. Klawe, and R. E. Tarjan, O(n log log n) polygon triangulation with simple data structures, *Proc. 6th Ann. ACM Symp. Comput. Geom.* (1990), pp. 34–43. — pp. 485–486 (prior work; integer-coordinate O(n log* n) bound), p. 488 (point-location approach not usable), p. 489 (chords extended on both sides; cylindrical plane), p. 521 (application pointer).
21. R. J. Lipton and R. E. Tarjan, A separator theorem for planar graphs, *SIAM J. Comput.* 36 (1979), 177–189. — pp. 485–486, 488 (planar separator theorem as a main tool), p. 514 (linear-time separator algorithm used in Lemma 3.6). *[The volume number "36" is as printed; the actual journal is SIAM J. Appl. Math. 36.]*
22. R. J. Lipton and R. E. Tarjan, Applications of a planar separator theorem, *SIAM J. Comput.* 9 (1980), 615–627. — p. 514: bound |D*| = O(μ^δ) for recursive separators with δ = 2/3.
23. D. E. Muller and F. P. Preparata, Finding the intersection of two convex polyhedra, *Theoret. Comput. Sci.* 7 (1978), 217–236. — p. 499: standard planar-subdivision representation (DCEL).
24. J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, New York, 1987. — p. 521: application pointer.
25. R. Seidel, A simple and fast incremental randomized algorithm for computing trapezoidal decompositions and for triangulating polygons, Manuscript, 1990. — pp. 485, 522: simplified randomized O(n log* n) algorithm; open problem.
26. S. Suri, A linear time algorithm for minimum link paths inside a simple polygon, *J. Comput. Vision Graphics Image Process.* 35 (1986), 99–110. — p. 521: application pointer.
27. R. E. Tarjan and C. J. Van Wyk, An O(n log log n)-time algorithm for triangulating a simple polygon, *SIAM J. Comput.* 17 (1988), 143–178. — p. 485 (prior work), p. 522 (on-line question; open problem on reporting self-intersections).
28. G. Toussaint, *Computational Morphology*, North-Holland, Amsterdam, 1988. — p. 486 (restricted classes), p. 521 (application pointer).
29. G. Toussaint, An Output-Complexity-Sensitive Polygon Triangulation Algorithm, Report SICS-86.3, McGill University, Montreal, 1988. — p. 486: restricted classes.
30. G. Toussaint and D. Avis, On a convex hull algorithm for polygons and its applications to triangulation problems, *Pattern Recognition* 15 (1982), 23–29. — p. 486: restricted classes.
31. C. K. Yap, A geometric consistency theorem for a symbolic perturbation scheme, *Proc. 4th Ann. ACM Symp. Comput. Geom.* (1988), pp. 134–142. — p. 488: symbolic perturbation to remove the equal-y-coordinate assumption.

Received February 1, 1990, and in revised form April 10, 1990, and January 24, 1991.

---

## 5. Dependency graph (Theorem 4.3 downward)

```
Theorem 4.3 (p. 521): visibility map + triangulation in linear time
├── [6], [11]: visibility map → triangulation in linear time (cited, not proved)
├── Puncturing a closed polygon into a nonclosed curve (p. 497, one sentence)
├── Degeneracy assumption: distinct y-coordinates (p. 488) ← [10], [31] symbolic perturbation
├── UP-PHASE is linear (p. 518, unnumbered): Σ_λ O(n 2^{−λ/76}) = O(n), β = 1/5
│   ├── Lemma 4.1 (canonical submap of a ≤2^λ-piece from processed lower grades)
│   │   ├── Lemma 3.5 (merge two submaps)  [applied O(log λ) levels × ≤2λ chains]
│   │   │   ├── Lemma 3.1 (fusion)
│   │   │   │   ├── Lemma 2.1 (removing a visible pair; regions closed under visibility)
│   │   │   │   ├── Lemma 2.3 (m = O(n₁/γ₁ + n₂/γ₂ + 1))
│   │   │   │   ├── tree structure of submaps (§2.2, Lemma 2.2)
│   │   │   │   ├── ray-shooter oracle (i), p. 501; local shooting (p. 502)
│   │   │   │   ├── double identification (§2.4)
│   │   │   │   └── sorting chord endpoints (edge name, then y) to build normal form
│   │   │   ├── Lemma 3.4 (restore conformality)
│   │   │   │   ├── bounded arcs per region after fusion (p. 508) ← Lemma 2.2 (≤2 runs), conformality of S_i
│   │   │   │   ├── Lemma 3.2 (find a visible pair between two arcs)
│   │   │   │   │   ├── Lemma 2.4 (topological shielding lemma) ← Jordan curve thm on the spherical plane (p. 489)
│   │   │   │   │   ├── arc-cutter oracle (ii), p. 501 (g, h)
│   │   │   │   │   ├── tree decomposition in normal form (iv) (§2.3; centroid, O(m log m + 1))
│   │   │   │   │   ├── local shooting (f) ← Lemma 2.1
│   │   │   │   │   └── Lemma 2.3 (O(h(γ₂)) vertices per leaf region)
│   │   │   │   ├── Lemma 3.3 (a nonadjacent visible pair exists when k > 4)
│   │   │   │   │   ├── visibility tree is a tree (§2.1 proof / Lemma 2.2) ← Lemma 2.1
│   │   │   │   │   ├── degree ≤ 4 in visibility tree ← distinct y-coordinates (p. 495)
│   │   │   │   │   └── region ↔ subtree correspondence, augmented maps (§2.2)
│   │   │   │   └── Lemma 2.3 (total arcs)
│   │   │   ├── §3.3 granularity enforcement (greedy chord removal; unproved monotonicity claim)
│   │   │   └── §2.3 tree decomposition O(m log m + 1); §2.4 normal form
│   │   ├── Lemma 3.6 (ray-shooting oracle on canonical submaps of lower grades) → f(γ)
│   │   │   ├── Lemma 2.3 (μ = O(m/γ + 1) faces; O(γ) noncollinear edges per face)
│   │   │   ├── S* construction and planarity of dual graph G ("classical result")
│   │   │   ├── [21] Lipton–Tarjan separator (2μ/3, √(8μ)), linear time
│   │   │   ├── [22] recursive separator bound |D*| = O(μ^{2/3})
│   │   │   ├── double identification (§2.4) + sorting (O(μ log m))
│   │   │   └── vertical line at x = +∞ cut by chords; O(log μ) binary search
│   │   ├── arc-cutter via chain decomposition of the up-phase (p. 513, p. 517) → g(γ) = O(λ), h(γ) ≤ 2^{⌈β⌈βλ⌉⌉}
│   │   ├── §3.3 granularity reset (monotonicity of canonical granularity)
│   │   ├── Lemma 2.3 (reset cost Σ 2^{k−⌈βk⌉} = O(2^{λ(1−β)}))
│   │   └── induction on grades ("all grades less than λ have been processed"; ⌈βλ⌉ < λ)
│   └── Lemma 3.6 (preprocess each grade-λ chain, cost nλ2^{−βλ})
└── DOWN-PHASE: Lemma 4.2 with l = λ = p gives V(P) in ≤ (c − 1/p)2^p = O(n)
    └── Lemma 4.2 (induction on λ)
        ├── Lemma 4.1 (canonical submaps of the pieces of each region boundary R*)
        ├── Lemma 3.5 (constant number of merges per region; T₁, T₂ "computed directly" with symbolic tilting)
        ├── §3.2 conformality restoration after reinterpreting a_ib_i as chords
        ├── §3.3 granularity check on the refined S* (semigranular → granular)
        ├── conformality of S (constant number of pieces per region, each ≤ 2^{⌈βλ⌉} edges)
        ├── up-phase structures still available for the oracles ("immediate to see")
        └── base case: λ constant → constant time per region
```

External-citation summary: proofs rely on [21] and [22] (separators), on [6]/[11] (final reduction), on [10]/[31] (degeneracy), and on nothing else; [4], [5], [18], [3], [14] are analogies or alternatives, not dependencies.

---

## 6. Informal, hand-wavy, or formalization-sensitive passages (with pages)

Listed roughly in page order. "Q:" marks the paper's phrase.

1. p. 488 / PDF p. 4 — Degeneracy: Q "the standard excuse still works: we can easily get around this assumption by applying the symbolic perturbation techniques of [10] and [31]." No argument that the algorithm's topological reasoning (double boundary, null chords, local extrema, degree ≤ 4) survives perturbation, nor that the output triangulation of the perturbed polygon is valid for the original.
2. p. 489 / PDF p. 5 — Spherical plane: reference point (0, +∞) fixed; Q "restricting ourselves to curves that avoid that point, but this is only a minor inconvenience." Chords that wrap through infinity pass through the line x = ±∞; whether a wrapping chord can pass through (0, +∞) itself (a chord at y = +∞ is impossible since chords are at finite y) is not discussed.
3. p. 490 / PDF p. 6 — Double boundary is an "infinitesimal width" device: Q "this is meaningful geometrically but not topologically"; the "inside of the turn" convention for null-length chords; duplicates at endpoints. All of the combinatorics of companions/duplicates is defined by figures (Fig. 2.2, 2.3). A formalization must define ∂C as an abstract cyclic sequence rather than a geometric object.
4. p. 491 / PDF p. 7 — Q "Roughly speaking, this direction points to the left of an observer walking clockwise around ∂C."
5. p. 492 / PDF p. 8 — Q "It is easy to see that the dual graph of the subdivision is a tree". A combinatorial proof follows, with the case "a is either the highest or lowest point of ∂C" (requires unique global extrema — again the distinct-y assumption).
6. p. 493 / PDF p. 9 — Augmented maps: Q "everything we said previously regarding canonical enumerations can be trivially extended to this new situation."
7. p. 494 / PDF p. 10 — Lemma 2.2 proof: Q "From this perspective, the lemma should be completely obvious." The parenthesis-system argument is sketched by analogy with [18].
8. p. 495 / PDF p. 11 — Tree decomposition: existence of a centroid edge leaving ≤ 3/4 of the edges on each side is asserted; it depends on degree ≤ 4 (conformality) but this dependency is not stated.
9. p. 496 / PDF p. 12 — Q "By using straightforward tree-labeling techniques we can find the centroid node … in linear time." Also the convention that a submap with no exit chord is γ-granular "by default".
10. p. 497 / PDF p. 13 — Lemma 2.3 proof: Q "It is trivial to show by induction on the size of the tree that E accounts for at least a fixed fraction of all the edges."; Q "From the conformality of the submap, however, we know that a given vertex of C can be used at most a constant number of times in this counting argument" (the constant is never computed). Also Q "a little hole can always be punctured if it is closed to begin with."
11. p. 498 / PDF p. 14 — Double-backing detection and double identification (six-arc worst case) are described operationally; correctness of the two-way binary search on edge names relies on the arc-sequence table being sorted consistently with the input table order, which is asserted.
12. p. 499 / PDF p. 15 — Q "For reasons which will become clear later, it would be a very bad idea to try to do so." (no explicit correspondence between the two sides of an edge). The reason is never made explicit later.
13. pp. 499–500 / PDF pp. 15–16 — Lemma 2.4 setup: the cyclic configuration of a, c, b, d is given only as "a, c, b occur in clockwise order" plus Fig. 2.8; Q "Which one can be determined by simple examination of the relative order of the points a, b, c, d, a′, b′ around the boundary of R" — the decision table is not given.
14. p. 501 / PDF p. 17 — Oracle interfaces: the arc-cutter's condition (3) exempts up to two single-edge pieces; the ray-shooter must report hits "in the absence of any obstacle except α′" — the report must also carry side flags; how side flags are computed for a hit on a wrapping chord is not discussed.
15. p. 502 / PDF p. 18 — Local shooting: Q "regions are closed under visibility, which is a corollary of Lemma 2.1" (no proof of the corollary).
16. pp. 503–504 / PDF pp. 19–20 — Start-up: Q "Technically, it is not quite true that a₀ is always a point of ∂C₂. … an infinitesimal deformation of ∂C₂ locally around a₀ can make c₀ see one. This is a minor technicality which will not affect the remainder of the fusion algorithm, so for simplicity we still go on saying that c₀ sees a point of ∂C₂ with respect to C." Tie-breaking on exit chords by "the region that we locally enter".
17. p. 505 / PDF p. 21 — Q "We have made several claims and skipped over important implementation issues in order to get the main idea of the algorithm across."
18. p. 506 / PDF p. 22 — Lemma 3.1 proof, case (ii): Q "We omit the proof since it is identical to the previous one, with the role of a_j now played by p′." Termination: Q "Obviously, the three cases rule out an infinite loop."
19. p. 506 / PDF p. 22 — Deciding whether a_j lies in R "can be directly inferred from the local orientation of the hit at s and which side of the double boundary is hit" — a constant-time test whose case analysis is not given; similarly "(a constant-time test)" for the proper-orientation check.
20. p. 507 / PDF p. 23 — Q "Very conservatively, all this work can be done in time O((n₁/γ₁ + n₂/γ₂ + 1) log(n₁ + n₂))." Normal-form construction after fusion is "straightforward".
21. pp. 507–508 / PDF pp. 23–24 — Remarks 1–2 describe alternative simplifications "at the expense of a slightly more complicated proof of correctness".
22. p. 508 / PDF p. 24 — Bounded number of arcs per region: Q "It is clear that each A_i belongs to ∂C₁ or ∂C₂ but not both"; "with the possible exception of the chords incident upon a₀ or a_{m+1}, every chord of S that connects two points of ∂C_i is also a chord of S_i" — asserted, not proved (it relies on the fusion only adding chords with an endpoint on the other side, plus null chords).
23. p. 509 / PDF p. 25 — Q "(Again, we must be careful that local shooting reports edges of P and does not tell us if the point hit is on the desired arc or is the companion of a point of the arc. We already discussed how local checking can decide which way it is in constant time, so we will not make further mention of that minor difficulty.)"
24. p. 510 / PDF p. 26 — Q "It is important that D should be homeomorphic to a closed disk and not to a 2-sphere, so the interior of ᾱ and, more generally, of C, should be understood as being very small but nonempty." Q "The reader will easily draw an example matching the case of Figure 2.8.1". Q "The key observation now is that B_j coincides precisely with one of α ∩ α₁ or α ∩ α₂" — asserted.
25. p. 511 / PDF p. 27 — Lemma 3.3: Q "it is immediate that at least one edge of the tree must be incident upon two faces … (For a simple proof, try all possible cases with five nodes of degree 1 and observe that the property remains true with the addition of more nodes.)" Also "for simplicity form a tree homomorphic to it by ignoring nodes of degree 2" and the planar embedding "that preserves the local orientation of the edges around the nodes".
26. p. 512 / PDF p. 28 — Lemma 3.4: "apply Lemma 3.2 to every pair of nonconsecutive arcs" — the number of iterations per region is implicitly O(1); Q "Lemma 3.2 always holds since region arcs can only become smaller." §3.3: Q "as observed in the proof of Lemma 3.2, no arc has more than γ₂ edges" (not actually observed there); Q "Chords need be processed only once since the removals cannot make any chord removable if it was not already so before" (unproved); Q "in this nondeterministic fashion"; Q "With the inconsequential assumption that γ_i = O(n₁ + n₂)".
27. p. 513 / PDF p. 29 — Q "We verify that all the requirements of the arc-cutting oracle are satisfied" appears later (p. 517) with no verification shown; here the arc-cutter's implementation is "postponed". S* faces "might have dangling edges or edges incident upon it on both sides" — S* is thus a planar *multigraph-like* subdivision; planarity of its dual is Q "a classical result of graph theory".
28. p. 514 / PDF p. 30 — Q "We easily verify that |D*| = O(μ^δ), provided that δ is chosen large enough; for example, δ = 2/3 [22]." Q "It can also be done faster by merging chord endpoints along both sides of ∂C." Q "The planarity of G works wonders for us." The vertical line "to the right of all the vertices of P" lives at x = ±∞ in the spherical plane; "Since the regions cut correspond to nodes of G lying on a path, sorting the intersections comes for free" (why the cut regions form a path in G is not argued).
29. p. 515 / PDF p. 31 — Q "If R and R′ are not the same then the two regions can be connected by a horizontal line segment that avoids all the regions dual to D*. It follows that the node w associated with R′ can be reached by a path in G from v that avoids D*." Assumes the horizontal segment crosses region boundaries only through shared S*-edges (true if the segment does not pass through a vertex; degenerate passes through vertices are not discussed).
30. p. 516 / PDF p. 32 — Padding to n = 2^p + 1 ("By padding the curve with additional vertices, if necessary") — padding must not create equal y-coordinates or change the triangulation; not discussed. Q "This work can be done naively for the early grades, so let us pick up the action at a grade λ larger than some appropriate constant".
31. p. 517 / PDF p. 33 — Q "we can trivially reset the granularity of each S_i to γ (Section 3.3)"; Q "any subarc α′ ⊆ α can be subdivided into a constant number of contiguous pieces (with no double-backing)"; Q "Assuming that ⌈βλ⌉ < λ (which is true for λ large enough)"; Q "We verify that all the requirements of the arc-cutting oracle are satisfied by this decomposition". The exact f, g, h include ceilings and a "λ" factor whose provenance (O(λ) subarcs) is informal.
32. p. 518 / PDF p. 34 — Q "the lemma follows readily"; the exponent simplification to O(n2^{−λ/76}) absorbs λ² log λ without comment. Lemma 4.2's statement uses "(c − 1/λ)2^l, where c is some constant large enough" — c must be chosen after the constant a of p. 520 and the base-case threshold; the quantifier order is left implicit.
33. p. 519–520 / PDF pp. 35–36 — Down-phase subtlety: Q "T₁ (resp. T₂) … are computed directly (tilting the edges a₁b₁ and a₂b₂ symbolically to keep the merging algorithm from complaining later)"; Q "Since we add at most a constant number of new edges to the input curve, all the oracle machinery needed for the merges is still available, i.e., the new edges create only constant-time multiplicative overhead"; Q "Again, it is immediate to see that all the required oracles are still available." The example treats a region with two arcs and two exit chords; the general case (up to four arcs/chords) is left to the reader. R* is "the boundary of R minus a vertex (to ensure that it is nonclosed)" — which vertex, and how V(R*) relates to chords of V(C) inside R, is not spelled out beyond "keeping only those both of whose endpoints lie on the arcs (in the double boundary sense) of the region R."
34. p. 520 / PDF p. 36 — Q "The time taken by this last round of merges is dominated by the cost of the earlier merges"; Q "We can only speak of semigranularity because some of the chords connecting the R*'s might be removable now."
35. p. 521 / PDF p. 37 — Theorem 4.3 has no proof paragraph; the final step relies on Q "As demonstrated in [6] and [11], a triangulation can be easily derived from the visibility map in linear time." The passage from the nonclosed-curve V(P) (with two-sided, wrapping chords) to an interior trapezoidation of the closed polygon is not described.
36. p. 521 / PDF p. 37 — §5 simplicity test: Q "In all likelihood the program will crash if the polygonal curve is not simple"; Q "this can be shown to contradict the local soundness of the map"; "By a continuity argument". (Application only; not needed for Theorem 4.3.)
37. p. 522 / PDF p. 38 — Q "(Recall that to have many vertices with the same y-coordinate is not a serious problem.)"; Q "it can be trivially shown that identifying the order types … requires Θ(n log n) bits". (Applications only.)

Global formalization concerns not tied to a single sentence:

* The whole correctness argument is "topological" on an idealized double boundary of infinitesimal width; several proofs (Lemma 2.1, 2.4, 3.1, 3.2) reason about regions "outside the thin polygon C" and about the closed disk D obtained by removing ∂ᾱ. A formal version needs a discrete combinatorial model of ∂C (cyclic sequence of sides/companions/duplicates) and an explicit statement of what "sees" means for points of ∂C that are companions/duplicates of the same point of C.
* Chords "wrapping around infinity" (p. 490) mean chords can cross the line x = ±∞; ray-shooting "toward the vertical line" (p. 514) uses that line. Any coordinate-based formalization must model the identification (−∞, y) = (+∞, y).
* All time bounds hide unspecified constants (e.g., "at most four arcs", "constant number of pieces", the separator constants, c and a in Lemma 4.2); the final exponents −1/76 (up-phase) and −1/375 (down-phase) are the only explicit numeric slacks.
* Function-class hygiene: f, g, h are required to be nondecreasing (p. 501) and this is used repeatedly with γ₁ ≤ γ₂; the up-phase's f(γ) = λ2^{β²λ/3 + 2βλ/3} is defined only at γ = 2^{⌈βλ⌉} and its monotonicity in γ is not checked.

---

## 7. Paper constructions and lemmas → formal declarations

This section maps the paper to the Lean development as it stands when the main theorem is proved
(`Chazelle.Core.linearTimeTriangulation`, `Chazelle/Core/MainTheorem.lean`).  Every name below was
checked to exist in the environment of `import Chazelle`.  The formal target accepts
any linear-time program (see `docs/hardening/contract.md` §5); this table documents that the
program actually built and proved follows Chazelle's algorithm, stage by stage (its departures
from the paper: `docs/hardening/refinement-design.md` §7).  "Spec" is the `Prop`
a stage must satisfy (a structured RAM program with a cost bound, `Meets`/`Exec` contracts of
`Chazelle/Core/SpecRam.lean`); "proof" is the theorem establishing it.  Sections 1–6 above
remain the reference for the paper's text.  The merge-level refinement theorem
`Chazelle.Refinement.chazelleProgram_refines` (`docs/hardening/refinement-design.md`) links the
run of the named program to an abstract model of the algorithm written from §§3–4.

### 7.1 Top level

| Paper | Formal declaration(s) | Notes |
|---|---|---|
| Theorem 4.3 (p. 521), triangulation conclusion | statement `Chazelle.LinearTimeTriangulation` (`Chazelle/Spec.lean`); proof `Chazelle.Core.linearTimeTriangulation`, re-exported as `Chazelle.linear_time_triangulation` (`Solution.lean`) | exact real RAM of `Spec.lean`; no general-position hypothesis |
| "visibility map, then triangulation" (pp. 486–487, 521) | `Chazelle.Core.linear_of_core : CoreStageSpec → FinalStageSpec → ShearInvarianceSpec → LinearTimeTriangulation`; the program is `Machine.Stmt.compile (seq s₁ s₂) 0 ++ [halt]` | `Chazelle.Core.CoreStageSpec` = visibility-map stage, `Chazelle.Core.FinalStageSpec` = map → triangulation |
| up-phase / down-phase organisation of §4 | `Chazelle.Core.CorePhasesSpec` = `SetupSpec ∧ (∃ X, UpPhaseSpec X ∧ DownPhaseSpec X) ∧ OutputSpec`; `Chazelle.Core.core_of_phasesH`, `Chazelle.Core.linear_of_corePhases`, `Chazelle.Core.linear_of_sweep_down` | the reduction chain `linear_of_sweep_down` → `linear_of_sweep` → … → `linear_of_fin` (`Core/ReductionNow*.lean`) records the order in which the obligations were discharged |
| the submitted program (named) | `Chazelle.Hardening.Program.chazelleProgram` = `Stmt.compile (guard chazelleT chazelleStmt) 0 ++ [halt]` (`chazelleProgram_eq`), `chazelleStmt = (Setup.prog ; chzUp ; chzDown ; Output.prog) ; Final.finalStmt`; specification `chazelleProgram_correct`, safety `chazelleProgram_safe` | structured listing `docs/hardening/program-listing.txt`; stage costs `docs/hardening/time-accounting.md` |
| unit-cost accounting of every stage | `Chazelle.Machine.Stmt.compile`, `Chazelle.Machine.runsWithin_of_exec` (structured code → `RunsWithin` with exact instruction count) | see `docs/hardening/structured-refinement.md`, `docs/hardening/time-accounting.md` |

### 7.2 Degeneracies (p. 488; symbolic perturbation [10], [31])

| Paper | Formal declaration(s) | Notes |
|---|---|---|
| "no two vertices with the same y-coordinate" removed by symbolic perturbation | shear `Chazelle.Core.shear`, `Chazelle.Core.GoodShear`, `Chazelle.Core.epsOf`, `Chazelle.Core.Qof`, `Chazelle.Core.ShearRel`; existence `Chazelle.Core.goodShearExists`; `Chazelle.Core.DistinctHeights`, `Chazelle.Core.YlexAgree`; transfer `Chazelle.Core.shearInvariance` | the input is **never** perturbed: the shear `(x, y) ↦ (x, y + εx)` is a proof device (ε is chosen by `Classical.choose` inside the correctness argument; the program never computes ε) |
| exact tests on perturbed points | `Chazelle.Core.SignKernelSpec`, proof `Chazelle.Core.signKernel`; symbolic points `Chazelle.Core.SymPt`; `Chazelle.Mountain.ylexLT` | every comparison is decided exactly from the original coordinates by lexicographic sign formulas, charged one RAM step per instruction |

### 7.3 Section 2: visibility maps, submaps, normal form

| Paper | Formal declaration(s) | Notes |
|---|---|---|
| curve C, double boundary ∂C, V(C) (pp. 489–491) | disk models `Chazelle.Core.Model`, `Chazelle.Core.chainModel` (box + slit domain of `Chazelle/Chain/*`), `Chazelle.Core.interiorModel` | the "infinitesimally thin" double boundary is replaced by an explicit domain (deviation S2/box-slit, `docs/design-subchain-model.md`) |
| Lemma 2.1 (chord separates) | `Chazelle.Chain.chord_separates`, `Chazelle.Visibility.chord_separates`; `Chazelle.Core.cutStructure` | |
| Lemma 2.2 (arcs; dual graph is a tree) | `Chazelle.Chain.dual_isTree`, `Chazelle.Visibility.dual_isTree`; `Chazelle.Core.regionTree`, `Chazelle.Core.chordSides`, `Chazelle.Core.arcsPerRegion`, `Chazelle.Core.topIdxSpec` | |
| Lemma 2.3 (γ-granular conformal submap: O(n/γ+1) regions) | `Chazelle.Core.Lemma23Spec`, proof `Chazelle.Core.lemma23`; degree bound `Chazelle.Core.FullDegSpec`, `Chazelle.Core.fullDegSpec` | stated for the sheared polygon (distinct heights) |
| conformality, granularity, weight (pp. 493–496) | `Chazelle.Core.Model.Conformal`, `Model.Granular`, `Model.Semigranular`, `Model.weight` (`Core/SpecBase.lean`) | |
| tree decomposition (§2.3), normal form (§2.4) | `Chazelle.Core.NF`, `Chazelle.Core.IsNF`, `Chazelle.Core.IsCanonicalNF`; build `Chazelle.Core.BuildNFSpec` / `Chazelle.Core.buildNF`; locate `Chazelle.Core.LocateSpec` / `Chazelle.Core.locate`; decomposition `Chazelle.Core.DecompSpec` / `Chazelle.Core.DecR.decomp` | RAM programs with linear cost |

### 7.4 Section 3: merging

| Paper | Formal declaration(s) | Notes |
|---|---|---|
| Lemma 3.1 (fusion) | `Chazelle.Core.FuseSpec`, `Chazelle.Core.FuseAsm.fuseSpec_of` (from the sweep and `buildNF`) | |
| the fusion sweep / local shooting (§3.1) | `Chazelle.Core.SweepSpec`, `Chazelle.Core.SweepSpecH`, `Chazelle.Core.SweepIo.sweepSpecH_of`, `Chazelle.Core.SweepEv.sweepEvSpec_of_rest`, last piece `Chazelle.Core.SweepEv.finTask` | redesigned for the box/slit model (S2) and three-label ties at the top (F2) |
| Lemmas 2.4, 3.2, 3.3, 3.4 (restoring conformality) | `Chazelle.Core.RestoreSpec`, `Chazelle.Core.restoreSpec`; search (Lemma 3.2) `Chazelle.Core.Restore.FindSpec`, `Chazelle.Core.Restore.findSpec`; `Chazelle.Merge.lemma_3_3`, `Chazelle.Merge.lemma_3_4` | |
| granularity enforcement (§3.3) | `Chazelle.Core.GranularizeSpec`, `Chazelle.Core.Gran.granularize'` | fixpoint version (a single pass is wrong) |
| Lemma 3.5 (merge) | `Chazelle.Core.MergeSpec`, `Chazelle.Core.MergeAsm.mergeSpec_of`, `Chazelle.Core.mergeSpec_of_sweep` | |
| oracles: ray shooter, arc cutter (p. 501) | `Chazelle.Core.OracleIface`, `Chazelle.Core.ShootCutSpec`, `Chazelle.Core.ShootCut.shootCutSpec`, `Chazelle.Core.ShootCut.cutter_ok` | |
| Lemma 3.6 (ray-shooting structure; planar separators [21], [22]) | `Chazelle.Core.OracleSpec`, `Chazelle.Core.oracleSpec`, `Chazelle.Core.OracleR.lemma36Oracle`; clusters `Chazelle.Core.ClusterSpec`, `Chazelle.Core.clusters`; `Chazelle.Separator.PlanarGraph.exists_clusters_cube` | |

### 7.5 Section 4: up phase, down phase

| Paper | Formal declaration(s) | Notes |
|---|---|---|
| padding, grades, setup (p. 516) | `Chazelle.Core.SetupSpec`, `Chazelle.Core.setupSpec` | |
| Lemma 4.1 (up-phase step) | `Chazelle.Core.Lemma41Spec`, `Chazelle.Core.L41.lemma41_of` | |
| up phase (grades λ = 0 … p) | `Chazelle.Core.UpPhaseSpec`, `Chazelle.Core.Up.upPhase_of'`, `Chazelle.Core.upPhase_of_sweep`, grade context `Chazelle.Core.gradeCtx`; naive early grades `Chazelle.Core.BruteSpec`, `Chazelle.Core.brute`, `Chazelle.Core.SweepIo.bruteSpec` | |
| Lemma 4.2 (down phase), hosts R* (pp. 519–520) | `Chazelle.Core.DownPhaseSpec`, `Chazelle.Core.DownPhaseSpecH`; host curves `Chazelle.Core.Host`; driver proved via `Chazelle.Core.DrvB.expSpec` (`Core/DownPhaseDrv*.lean`) | clockwise polygons by the mirror construction (F-D7) |
| output of the map | `Chazelle.Core.OutputSpec`, `Chazelle.Core.outputSpecH`, `Chazelle.Core.TablesReady` | trapezoid table of the interior map |

### 7.6 Final stage: visibility map → triangulation ([6], [11]; p. 521)

| Paper | Formal declaration(s) | Notes |
|---|---|---|
| triangulation from the trapezoidal decomposition in linear time | `Chazelle.Core.FinalStageSpec`, proof `Chazelle.Final.finalStage` (`Chazelle/Final/*`, `Chazelle/Split/*`, `Chazelle/Mountain/*`); monotone mountains `Chazelle.Mountain.mountain_triangulates` | the paper gives no algorithm; the bridge from the nonclosed-curve map to the interior trapezoidation is formalized (puncturing, `Chazelle.Chain.puncture`) |
| Jordan curve theorem (used throughout) | `Chazelle.Jordan.two_components` and `Chazelle/Jordan/*` | polygonal, in the plane |

### 7.7 Not part of the map

Earlier, non-linear relatives kept in the library: `Chazelle.Existence.exists_triangulation`
(existence of a triangulation), `Chazelle.EarClip.earClipProgram_triangulates` (a verified cubic
ear-clipping RAM program).  They are not stages of the algorithm (some of their lemmas are reused
as geometric and RAM building blocks).
