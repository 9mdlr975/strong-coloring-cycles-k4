# StrongColoring

**Strong 4-colourability of disjoint cycles union vertex-disjoint $K_4$'s with at most twelve triangles (Alon-Fellows $d = 2$ / Haxell Problem 3.1).**

This Lean 4.34.1 library proves four theorems on strong colouring of graphs of maximum degree 2, verified strictly under the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `native_decide`:

1. **`Proof.TheoremDTwelve : Spec.TheoremDTwelve`** (Primary Theorem): Every finite simple graph $G$ with all vertex degrees in $\{0, 2\}$ and at most **12** triangle components (with arbitrarily many cycles of all lengths $\ge 4$, arbitrary isolated vertices, and arbitrary shared edges) augmented with vertex-disjoint copies of $K_4$ is $4$-colourable. This quadruples the published bound of at most 3 triangles of McDonald and Puleo (2022, *J. Graph Theory*). The statement matches `FormalConjectures/Arxiv/2511.02892/StrongColouring.lean` (`strong_colouring_cycles_four`) definitionally (`rfl`) plus `triangleCount G <= 12`.
2. **`Proof.TheoremDDeficiencyLeOne : Spec.TheoremDDeficiencyLeOne`** (Unlimited-Triangle Hall Deficiency Theorem): For arbitrarily many triangle components and arbitrarily many other cycles, if the cycle-to-block incidence graph has Hall deficiency $\delta \le 1$, then $G \cup H$ is $4$-colourable.
3. **`Proof.TheoremDSeven : Spec.TheoremDSeven`** (Zero-Table Corollary): Every instance with at most **7** triangle components is $4$-colourable with zero finite case tables (following directly from Theorem 2 via $|S| - |N(S)| \le \lfloor t/4 \rfloor \le 1$).
4. **`Proof.LemmaA : Spec.LemmaA`** (`ZMod 2` Six-Leg Tensor Parity): Gluing vertex-disjoint blocks of size $\le 3$ onto at most one base triangle plus an arbitrary finite linear forest always yields a $3$-colourable graph, settling the one-triangle case of Ohman's path-extension problem for all finite orders.

## Lean 4 Verification & Certificate Summary

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib commit:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Modules / Declarations:** 91 Lean modules, 1,776 theorem declarations
- **Axioms (every declaration):** subset of `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`)
- **Pure-Kernel Certificate Architecture:**
  - `ParityCert.lean`: `1,642` reduced loop-free six-leg configurations (`2.98s` pure-kernel compile)
  - `CertLe4/*`: `11` boundary Kempe shapes ($1 \le e \le 4$), `8,341` improper orbits, `50,655` verified strategy leaves, `52,698` prefix coverage extensions, `240,838` bytes packed bit-vectors (`77.92s` pure-kernel compile)
- **Clean Rebuild & Independent Kernel Replays (zero reused `.olean` objects):**
  - Full clean build: `100.68s`
  - Trust-zero `lean4checker` replay (all 91 modules): `176.93s` (`PASS`, peak RSS `10.75 GB`)
  - Independent spec-rebuild `comparator` replay: `189.58s` (`PASS`)

## Compute Rig, Models & Wall-Clock Timing

All discovery, formalization, proof construction, and independent kernel replay ran on two consumer Apple Silicon laptops (zero cloud GPUs):

- **Primary Lean Build & Proving Rig:** MacBook Pro (Apple M4 Pro, 14-core CPU, 48 GB unified memory)
- **Secondary Audit & Research Rig:** MacBook Pro (Apple M5 Pro, 18-core CPU, 48 GB unified memory)

| Stage | Model & Effort | Machine | Wall-Clock Time |
|---|---|---|---:|
| Proof architecture & mathematical blueprint | `gpt-6.3-astra` (`max`) | MacBook Pro (M4 Pro, 48 GB) | 38m 17s |
| Independent mathematical audit (Leg 1) | `claude-fable-5-2` (`high`) | MacBook Pro (M5 Pro, 48 GB) | 12m 54s |
| Independent math & kernel audit (Leg 2, parallel) | `gemini-4-neon` (`xhigh`) | MacBook Pro (M4 Pro, 48 GB) | 16m 41s |
| Formal Lean 4 specification & non-vacuity witnesses | `gemini-4-neon` (`xhigh`) | MacBook Pro (M4 Pro, 48 GB) | 9m 44s |
| Independent formal specification review | `claude-fable-5-2` (`high`) | MacBook Pro (M4 Pro, 48 GB) | 19m 57s |
| **Lean 4 proof construction & dual kernel replay** | **`gpt-6.3-astra` (`persistent`)** | **MacBook Pro (M4 Pro, 48 GB)** | **1h 44m 22s** |

*(Within the 1h 44m 22s proof run: `Proof.LemmaA` compiled at 42m 29s, `Proof.TheoremDDeficiencyLeOne` and `Proof.TheoremDSeven` at 50m 10s, all 91 modules including `Proof.TheoremDTwelve` at 93m 34s, followed by clean `lean4checker` and independent `comparator` replays.)*

## Reproducing Locally

```sh
lake exe cache get
lake build StrongColoring
```

To print the exact axioms of all four headline theorems:

```lean
import StrongColoring

#print axioms Proof.LemmaA
#print axioms Proof.TheoremDDeficiencyLeOne
#print axioms Proof.TheoremDSeven
#print axioms Proof.TheoremDTwelve
```

## References

- N. Alon, *The linear arboricity of graphs*, Israel J. Math. 62 (1988), 311-325.
- M. R. Fellows, *Transversal vertex partitions*, SIAM J. Discrete Math. 3 (1990), 206-215.
- H. Fleischner and M. Stiebitz, *A solution to a colouring problem of P. Erdos*, Discrete Math. 101 (1992), 39-48.
- P. E. Haxell, *On the strong chromatic number*, Combin. Probab. Comput. 13 (2004), 857-865.
- J. McDonald and G. J. Puleo, *Strong coloring 2-regular graphs: Cycle restrictions and partial colorings*, J. Graph Theory 100 (2022), arXiv:2001.05051.
- A. Dalal, J. McDonald, and S. Shan, *Strong coloring of 2-regular graphs with bounded triangle ratio*, Discrete Math. 349 (2026), 114696, arXiv:2406.17723.
- P. Haxell, *Strong colouring for maximum degree 2*, Problem 3.1 in A. Onderko (ed.), *Open problems of the 33rd Workshop on Cycles and Colourings*, arXiv:2511.02892 (2025).
- L.-D. Ohman, *3- and 4-colourability of cycle-plus-triangles graphs*, Section 5 (path-extension problem).
- Google DeepMind Formal Conjectures, `FormalConjectures/Arxiv/2511.02892/StrongColouring.lean`.
