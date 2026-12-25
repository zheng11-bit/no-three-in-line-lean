# No-Three-in-Line Lean 4 Formalization

A complete **Lean 4.36.0 + Mathlib** formalization proving unconditionally that for all sufficiently large $n$, the $n \times n$ integer grid contains a general-position subset (no three points collinear) of size at least $1.50003\,n$ via the **probabilistic three-band lattice process, Differential Equation Method (DEM), Fourier arithmetic smoothing, and Phase-2 continuum quadtree subcriticality certificate**.

## Main Formalized Theorems

Defined in [`NoThreeInLine/VerificationTarget.lean`](NoThreeInLine/VerificationTarget.lean) and [`NoThreeInLine/Closure/UnconditionalMainTheorem.lean`](NoThreeInLine/Closure/UnconditionalMainTheorem.lean):

```lean
def PaperMainTarget : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (Fin n × Fin n),
      NoThreeInLine.GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card

theorem paperMainTarget_unconditional : PaperMainTarget
```

Additional unconditional theorems proved in the same closure:
- `NoThreeInLine.Closure.f2_strict_unconditional`: $150003017 \cdot n < 100000000 \cdot f_2(n)$ for all sufficiently large $n$.
- `NoThreeInLine.Closure.exactFloorPointCount_unconditional`: exact floor witness of size $\lfloor \frac{4800096573089}{3200000000000} n \rfloor$.
- `NoThreeInLine.Closure.thm14_unconditional`: the concrete three-band Markov lattice process completes all $\lfloor \text{certMass} \cdot n \rfloor$ steps without aborting with probability $1 - o(1)$.
- `paperMainTarget_from_phase2Cert`: 100% pure-kernel reduction from `Phase2CertProp` to verbatim `PaperMainTarget`.

## Repository Architecture

The verification closure of `NoThreeInLine.VerificationTarget` + `NoThreeInLine.AxiomAudit` comprises **517 Lean modules** (**29,359** verified proofs; **578** `.lean` files in total across the repository including pure-kernel `BradyQ32` research modules):

- `NoThreeInLine/Process/` — Three-band Markov lattice process (`FullThreeBandKernel`), finite path probability space (`sum_pathWeight_eq_one`), and abort-to-existence bridge.
- `NoThreeInLine/DEM/` & `NoThreeInLine/Prob/` — Differential Equation Method (DEM) trajectory tracking, martingale/polynomial concentration inequalities, and stopping-time tail machinery.
- `NoThreeInLine/Geometry/` — Plücker solution bounds (`plucker_solutions_card_le`), micro-triangle area/counting bounds, and triangle coverings.
- `NoThreeInLine/Analytic/` — $P_{18}$ path arithmetic smoothness (`PathArithSmoothConcrete.lean`) via 1D/2D periodic tent functions, exact Fourier coefficients, Wiener $\ell^1$ truncation bounds, and convex `StripPoly` collars.
- `NoThreeInLine/Closure/` — Full concrete closure of all four stopping-time tails (`ConcretePaperFullFourTails`), active-window density tracking, characteristic energy drift, and unconditional main theorem assembly.
- `NoThreeInLine/Continuum/` — Continuum density profile, pure-kernel quadtree checker soundness (`QuadtreeFast`), 594-stage Phase-2 certificate (`Phase2Cert/GridBridge.lean`, `Chunk00..Chunk31.lean`), and pure-kernel `BradyQ32` / `BradyQ32HybridForest` certificate prototypes.
- `scripts/` — Fail-closed verification & batch build infrastructure (`colab_audit.sh`, `colab_axiom_audit.lean`, `colab_build_batch.py`, `colab_phase2_and_main.txt`).
- `data/` — Certificate and reference grid data files.

## Explicit Axiom & Trust Boundary

Zero `sorry`, zero `admit`, zero custom mathematical axioms:

- **All mathematical reductions & soundness bridges** (`paperMainTarget_from_phase2Cert`, `concretePaperFullFourTails_of_phase2Cert`, `thm14_prob_one_of_phase2Cert`, `fastCheckStageRangeArr_sound`, `alphaRho_phase2_range_lt_of_fastQuadArr`, etc.) depend **strictly on the 3 standard Lean axioms**:
  ```text
  [propext, Classical.choice, Quot.sound]
  ```
- **Unconditional targets** (`paperMainTarget_unconditional`, `thm14_unconditional`, `exactFloorPointCount_unconditional`, `f2_strict_unconditional`, etc.) additionally depend on **66 named Lean 4.36 `native_decide` integer checks**:
  - 2 packed-grid equality checks in `NoThreeInLine/Continuum/Phase2Cert/GridBridge.lean` (`certStageArr_eq`, `certValArr_eq`);
  - 64 chunk checks (`chunk00..chunk31_{cover,stages}_ok`) covering all **594** Phase-2 stages, **99,624** active cells, **573,360** quadtree leaves, and **181,421,616** slope bins.

This exact axiom inventory (3 standard + 66 Phase-2 native checks; 11 legacy M400 checks outside the main theorem closure; 77 total across the repository) is machine-checked both in-kernel by [`scripts/colab_axiom_audit.lean`](scripts/colab_axiom_audit.lean) and externally by [`scripts/colab_audit.sh`](scripts/colab_audit.sh).

## Independent Reproduction & Verification

### Locked Toolchain
- **Lean**: `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Mathlib**: locked in [`lake-manifest.json`](lake-manifest.json) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Recommended machine**: Linux x86_64 with ≥ 32–50 GiB RAM (full zero-cache from-source build takes ~10 hours on a 4-core / 50 GiB RAM machine).

### Full Verification Commands (Linux)

```bash
# 1. Build all dependencies and base modules + four-tails assembly
lake build NoThreeInLine.Closure.ConcreteFourTailsAssembly

# 2. Build Phase-2 native dynlibs + 32 chunks + unconditional main targets
python3 scripts/colab_build_batch.py scripts/colab_phase2_and_main.txt \
  --phase2-native --jobs 4 --logs ./build_logs

# 3. Run the 7-stage fail-closed acceptance audit (includes leanchecker --fresh replay)
REPO="$PWD" RUN_LEANCHECKER=1 bash scripts/colab_audit.sh
```

`scripts/colab_audit.sh` verifies:
1. Locked Lean 4.36.0 toolchain and clean locked Git revisions for all 9 Lake packages;
2. Stateful Lean lexer scan across all 578 `.lean` files (0 forbidden tokens, exact `native_decide` inventory);
3. Presence and exact 40-byte NUL-padded Lean 4.36.0 headers + commit SHA across all 517 required `.olean` artifacts;
4. Full `#print axioms` checks on `VerificationTarget.lean` (10), `AxiomAudit.lean` (288), and `scripts/colab_axiom_audit.lean` (34 + in-kernel proof walk across 516 modules / 29,359 proofs);
5. Total-consumption external parser verifying all 332 axiom records against exact whitelists;
6. Fresh independent kernel replay via `lake env leanchecker --fresh --verbose NoThreeInLine.VerificationTarget`.
