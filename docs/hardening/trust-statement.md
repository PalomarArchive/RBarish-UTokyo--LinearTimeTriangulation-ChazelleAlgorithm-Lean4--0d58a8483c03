# Trust statement

What a reader has to trust to accept `Chazelle.linear_time_triangulation :
Chazelle.LinearTimeTriangulation`, and what is checked mechanically.  Reproduction:
`scripts/validate.sh` (records in `docs/verification/validation/`), `scripts/run_comparator.sh`.

## 1. What is claimed

The proposition `Chazelle.LinearTimeTriangulation` of `Chazelle/Spec.lean` (displayed word for word
in `Challenge.lean`) has a proof, `Chazelle.Core.linearTimeTriangulation`
(`Chazelle/Core/MainTheorem.lean`), re-exported as `Chazelle.linear_time_triangulation` by
`Solution.lean`.  Its meaning in words: `docs/hardening/contract.md`.

## 2. Axioms

Only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorryAx`,
no custom `axiom`, no `Lean.ofReduceBool`/`Lean.trustCompiler` (no `native_decide`), no
`implemented_by`/`extern` in the proof.  Checked four independent ways:

1. `lake comparator` with `permitted_axioms = [propext, Quot.sound, Classical.choice]`
   (`comparator.json`), Palomar's judge;
2. `scripts/audit_axioms.py` — `Lean.collectAxioms` of **every** declaration (auxiliary and
   private ones included) of every `Chazelle.*` module, `Solution` and `Validation`, with
   `import all`; only the Challenge's deliberate hole may use `sorryAx`.  A `Chazelle/` file
   outside the library's import closure would be audited in its own environment
   (`acceptance-manifest.md`, "Orphan modules"); there is none.  Result: PASS
   (`docs/verification/validation/LATEST.md`, `axioms.txt` of the run);
3. the axiom records of every NDJSON export replayed by the external kernels
   (`scripts/replay_nanoda.py` fails on any other axiom record; nanoda runs with
   `unpermitted_axiom_hard_error`);
4. `Validation.lean`: `#print axioms` under `#guard_msgs` for the headline theorem and an
   allowlist check (`#require_theorem`/`#require_def`) for every required result.

`Classical.choice` is used in proofs (e.g. the choice of the symbolic shear ε); program data is
computable (`#require_def` checks computability of the named program and interpreters once
they are listed).

## 3. Kernels and checkers

All checkers are the ones bundled with the pinned toolchain (the `bin` directory of
`lean --print-prefix`, i.e. the elan toolchain `leanprover--lean4---v4.35.0-rc2`).  SHA-256 of
the binaries used:

| checker | role | SHA-256 |
|---|---|---|
| `lean` (kernel during elaboration) | builds `Chazelle`, `Challenge`, `Solution`, `Validation` | `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38` |
| `leanexport` | writes lean4export NDJSON (format 3.1.0) | `c5bc1a10a21e22cbb3671d65987cdef2076833b14182d823ccb2153adf2fa954` |
| `leanchecker` | Lean's kernel replay: `--from-export FILE`, and `--fresh Validation` (every constant of the complete import closure, Lean core and Mathlib included, replayed into an empty environment; ≈ 35 min, ≈ 4.5 GB) | `9e36e955a251b1313c8eb5b7fa101282d51df109d34d8bb7c1cfdf51985aba29` |
| `nanoda_bin` | independent kernel (Rust), used by Palomar | `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8` |
| `con-ron` | independent kernel, used by Palomar | `4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef` |
| `leanchecker-paranoid` | `--paranoid` extra | `ccd20c9ba4ad795e0969b9cd2dc386e58e4d885f7dcde6ce9d32101634ccb744` |
| `lean4lean` | `--paranoid` extra: second checker (Lean kernel reimplemented in Lean) | `baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97` |
| `con-leche` | `--paranoid` extra | `a6380d68b4fb364189821dd4692569c11536de0a1e3aaefea06028c0d67bb193` |
| `lake` (`lake comparator`) | Palomar's judge | `8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1` |

**Second checker: lean4lean, pinned version and divergences.**  The bundled `lean4lean`
(SHA-256 above) is built against Lean `4.35.0-nightly-2026-09-06` (githash
`c155094f54eab345cca3da867dbd888a34fbf0d2`, from the binary), not against the project's
`v4.35.0-rc2`.  Divergences found:

* `lake env lean4lean [--fresh] MODULE` (its leanchecker-compatible mode) **cannot read** the
  project's `.olean` files: `failed to read file '.../Chazelle/Spec.olean', incompatible header`.
  So lean4lean is run only on NDJSON exports: `lean4lean --import FILE.ndjson`, as
  `scripts/replay_nanoda.py --paranoid` and `lake comparator --paranoid` do.  On exports it
  has accepted every unit replayed with `--paranoid` (e.g. a whole-library export of 41 266
  declarations); its run on the final `Solution` export and on the `Validation` export is
  recorded by `scripts/validate.sh --paranoid` (`docs/verification/validation/`).
* **Fuel.** Its default `lazyDelta` fuel is too small for this development: it reports
  `(kernel) deterministic timeout` on `Chazelle.Core.ShotList.leafCmp_exec`, a lemma that needs
  a large definitional unfolding. `scripts/replay_nanoda.py` therefore runs
  it with `--config:lazyDelta=1000000000`. Fuel only bounds the work; it never turns a failing
  check into a passing one.
* It does not police axioms (like `leanchecker`); the axiom check is done separately (§2).
* No disagreement with the Lean kernel, nanoda or con-ron has been observed: no declaration
  accepted by one checker was rejected by another, apart from the known, by-design rejection by
  the external kernels of `partial`/`unsafe` code-generation companions (`foo._unsafe_rec`),
  which no proof uses and which are therefore not export targets (`docs/verification/README.md`
  §4).
* The con-* checkers embed a prelude export stamped `lean 4.33.0` (githash
  `d8b18978322de05a8f3dba51ef03cf5461676c17`); they read format-3.1.0 exports of any version.
* Historical: con-ron runs out of fuel on proofs that rely on large definitional unfolding;
  such proofs were restructured (opaque cost terms) until con-ron accepted them.

## 4. Toolchain provenance

* `lean-toolchain`: `leanprover/lean4:v4.35.0-rc2`; `lean --version`: `Lean (version
  4.35.0-rc2, x86_64-unknown-linux-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b,
  Release)`; the elan-managed toolchain directory `leanprover--lean4---v4.35.0-rc2` (official
  `leanprover/lean4` release).
* Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` = tag `v4.35.0-rc2` of
  `leanprover-community/mathlib4`, whose `lean-toolchain` is the same; its dependency closure is
  pinned by `lake-manifest.json` (full SHAs), as Palomar requires.
* Palomar's verifier uses the same bundled tools of the selected toolchain ("Everything that
  judges a submission comes from `lean-toolchain`").
* The Mathlib build used for validation was produced from source (the Mathlib cache was not
  reachable from the build machine); a verifier rebuilds from the pinned sources anyway.


## 5. What the generator and the scripts are trusted for

* **`scripts/gen_challenge.py`: nothing logical.**  It produces the display text of
  `Challenge.lean`.  That the Challenge's constants are the Spec's is checked by `lake
  comparator` (full `ConstantInfo` equality — kind, universe parameters, type and value — of the
  whole transitive closure of the statement, Lean core and Mathlib included) and independently
  by `Checks/SpecIdentity.lean` (both modules loaded with `import all` into two environments;
  every constant of each declared by the other with equal `ConstantInfo` and equal docstring;
  the target theorem's type is exactly `Chazelle.LinearTimeTriangulation`; the closure of the
  target, 8861 constants, is equal).  A kernel-checked *proposition* stating this identity
  cannot be written: no Lean file can import both modules, since they declare the same names.
  Only the Challenge's module docstring (narrative text) is generator-specific.
* **`Validation.lean`'s commands** (`#require_theorem`, `#require_def`, `#require_spec_closure`)
  are a small metaprogram (~100 lines) a reviewer can read; they compare `Expr`s syntactically
  and call `Lean.collectAxioms`.  Their behaviour on wrong inputs is tested by the negative
  self-test of `scripts/validate.sh` (step `selftest`).  Under the module system an imported
  theorem is seen through its module's public interface (proof not loaded, presented as an
  axiom-like constant); the commands then rely on `collectAxioms` to see that it is not an
  axiom, and the full-closure checks of §2 and §3 do not depend on this view.
* **Kernel replays**: trusted as kernels; `scripts/replay_nanoda.py` only drives them and
  scans export records.

## 6. What a human must still check

1. **The reading of `Chazelle/Spec.lean`** (≈ 330 lines, ≈ 60 of definitions): that `Simple`,
   `filled`, `Triangulates`, the instruction set, `step`, `run`, `RunsWithin` and
   `LinearTimeTriangulation` mean what `docs/hardening/contract.md` says.  The companion theorems
   (geometry validation and machine semantics, `docs/hardening/acceptance-manifest.md` §§4–5) are evidence for this reading, not a
   replacement: they are themselves statements a human reads.
2. **The Mathlib notions used by the Spec**: `ℝ`, the product topology on `ℝ × ℝ`,
   `connectedComponentIn`, `interior`, `convexHull ℝ`, `List.getD`, `Set`.  `Validation.lean`
   pins the instances (`Point = ℝ × ℝ`, product topology, the metric topology of `ℝ`, the
   componentwise module structure).
3. **The organizer's expected types in `Validation.lean`**: that they are the intended
   statements.
4. That the trusted inputs reviewed are the ones validated: compare the SHA-256 list in the
   validation record with the files read.
5. The usual base: the Lean kernel implementation(s), the OS, the hardware.
