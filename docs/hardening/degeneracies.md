# Degeneracies: symbolic perturbation, implemented and charged

The specification assumes no general position. Coordinates are arbitrary reals; equal
coordinates, horizontal and vertical edges, consecutive collinear (straight-angle) vertices and
the smallest polygons (`n = 3`) are all valid inputs. This note explains how the named program
handles them, and why the proof never relies on "choose a sufficiently small ε" for the
*algorithm*.

## 1. What the algorithm computes

Chazelle's algorithm needs distinct vertex heights (paper, p. 488) and symbolically tilted
internal edges (p. 519). The development does **not perturb the input**:

* **The polygon triangulated is the input `P` itself.** The output triangles are triples of
  input indices, and the theorem is `P.Triangulates out` for the given `P`.
  `Polygon.Triangulates` (`Chazelle/Spec.lean`) requires:
  * `T.length + 2 = n`;
  * coverage of `P.filled`;
  * pairwise disjoint interiors;
  * conformity;
  * `validTriangle`: three distinct indices below `n` whose points are not collinear, so there
    are no collapsed triangles.

  By `Hardening/Combinatorics/UsesAll.lean`, every input vertex, straight-angle ones included,
  occurs in some output triangle.
* **The machine never computes an ε.** Each geometric test of the visibility-map stage compares
  two *symbolic points* (`SymPt`, `Chazelle/Core/SpecBase.lean`), or takes the orientation sign of
  three. A symbolic point is either an input vertex or the point of an input edge at the height
  of an input vertex. Each test is decided *exactly from the input coordinates* by a
  lexicographic sign rule: the sign of the lowest nonzero coefficient of a polynomial in a formal
  ε of degree at most 4. This is the sign kernel `SignK.signProg` (`Chazelle/Core/SignKernel.lean`).
  It costs at most 230 instructions per test:
  * `readX`/`readY` of the needed vertices;
  * `subR`/`mulR` for the coefficients;
  * branches `brLtR` for the lexicographic sign.

  It is called through the `Meets` specifications like every other subroutine, and its cost is
  included in the stage constants (`docs/hardening/time-accounting.md`).
* The final stage (`Chazelle/Final/*`) reads `P` directly. Its tests are orientation signs, which
  are shear-invariant (`det_shearPt`), and `(y, x)`-lexicographic comparisons of vertices
  (`YlexAgree`).

## 2. What the proof uses

The *analysis* of the visibility-map stage is carried out for the sheared polygon
`Qof P = shear (epsOf P) P` (`(x, y) ↦ (x, y + ε x)`). This is a genuine simple polygon with
pairwise distinct heights, so the Euclidean library applies to it unchanged. The parameter is
chosen among the *good* values (`GoodShear P ε`):

* `ε > 0`;
* distinct heights;
* `YlexAgree P (shear ε P)`;
* `StableAt P ε`: every sign test on symbolic points has, at `ε`, the truth value it has for all
  smaller positive `ε'`.

Three facts make this sound and fully proved, not assumed:

1. `goodShearExists` (`Chazelle/Core/ShearGood.lean`) **proves** that every simple polygon has a
   good ε: only finitely many values are bad (each test is a polynomial sign). It is a theorem,
   not a hypothesis. Its witness is used only inside proofs.
2. `SignK.signTest_iff_lex`: by stability, the truth value of a test in `Qof P` *equals* the
   lexicographic sign the machine computes. The machine therefore computes on `P` exactly what
   the analysis assumes about `Qof P`.
3. `shearInvariance` (`Chazelle/Core/ShearInv.lean`): simplicity transfers, and a list of index
   triples triangulates `shear ε P` **iff** it triangulates `P`. The final assembly
   (`linear_of_core`, `chz_assemble`) concludes `P.Triangulates out` from
   `(Qof P).Triangulates out` through it.

So the perturbation is symbolic and *infinitesimal in effect*: no positive ε is ever fixed by
the algorithm, and nothing depends on an ε being "small enough" beyond the proved stability. The
output is checked against the unperturbed polygon.

## 3. The degenerate cases

| case | handled by |
|---|---|
| equal `y`-coordinates, horizontal edges | heights compared `(y, x)`-lexicographically (`YlexAgree`); the sheared heights are distinct |
| equal `x`-coordinates, vertical edges | the shear's `y + ε x` term breaks ties in the trapezoid structure; tests are symbolic |
| consecutive collinear (straight-angle) vertices | kept as vertices; orientation tests return exact zero (`SignFacts` includes `det = 0`); every vertex index is used (`UsesAll`) |
| `n = 3` | handled by the same code; `Triangulates` forces one triangle, and positivity of its area is the `validTriangle` condition |
| repeated or overlapping vertices | not simple; behaviour unspecified (the contract, `docs/hardening/contract.md`) |

The regression suite (`Chazelle/Hardening/Examples/*`) contains proved examples of these
shapes (long collinear chains, repeated coordinate values, reversed orientation).
