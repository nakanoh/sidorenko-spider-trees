# Tournament anti-Sidorenko orientations of spider trees

A spider consists of paths meeting only at their common initial vertex. Write
$k$ for the number of legs, $l_i$ for their positive integer lengths in edges,
and $L=\sum_i l_i$. This project proves two sufficient conditions for $k\ge4$.
For each covered spider $T$ it constructs an orientation $D$ **before** the host
is chosen. Every nonempty finite tournament $G$ then satisfies

$$
t(D,G)=\frac{\#\operatorname{Hom}(D,G)}{|V(G)|^{|V(T)|}}\le (1/2)^{|E(T)|}=2^{-L}.
$$

The maps in this formula can identify vertices. A one-vertex host is included.
Both choices of orientation work on any isomorphic copy of the spider.

## Statements of record

All eight names below have the prefix `SidorenkoConjecture.`. The first seven
prove `Spider.Certificate`, which certifies the tree property, the exact edge
count, the specified orientation and the density inequality. The eighth gives
the restricted upstream statement in its original quantifier order.

| Declaration | Hypotheses and conclusion |
| --- | --- |
| `spider_outward` | Direct every edge away from the centre if $3(L-2k)\ge16(2^k-k-1)$. |
| `spider_four` | All four-leg spiders with $L\ge67$ admit the outward orientation. |
| `spider_five` | All five-leg spiders with $L\ge149$ admit the outward orientation. |
| `spider_six` | All six-leg spiders with $L\ge316$ admit the outward orientation. |
| `spider_234m` | Legs $(2,3,4,m)$ with $m\ge58$ admit the outward orientation. |
| `spider_alternating` | Sort the lengths in nondecreasing order. Reverse only the first edge of legs numbered 2, 4, 6 and so on. All other edges point outward. Require $L\ge2k+160$ for even $k$, or $L\ge2k+216$ for odd $k$. |
| `spider_distinct` | For strictly increasing positive lengths, the alternating construction needs no extra length bound when $k$ is even and at least 20, or odd and at least 23. |
| `tournament_anti_sidorenko_trees_of_spider` | For the union of the two families, an orientation exists with the finite tournament bound above. |

The general outward theorem allows repeated lengths in any order. The alternating
theorem takes the sorted list as input and permits ties. The distinct-length
corollary uses $2L\ge k(k+1)$. For four legs, the condition becomes
$3(L-8)\ge176$. At $L=66$ the left side is 174. At $L=67$ it is 177.
This verifies the cutoff for this sufficient condition. It does not assert that
a smaller spider violates the density bound.

## Scope and alignment

The reference is the [finite TAS trees question, lines 154–162](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SidorenkoConjecture.lean#L154-L162).
Its blob is `88c4f17a2e4d56c9cd6684613d010089bae31e88`. The last theorem
renames the upstream question and inserts exactly one family restriction,
`Covered T`, before the tree hypothesis. This predicate uses only integer
conditions and undirected graph isomorphism. The tree and host types have
independent universes. The project contains no assumption about a density bound
or an unproved external result.

The project leaves the finite question for all trees open. It makes no claim
about every four-leg spider, optimal thresholds, tournamentons, or mathematical
priority. The separate undirected bipartite statement at the start of the
pinned file is recorded there in negated form, with a counterexample reference.
No assertion about that problem is part of this comparison.

[The upstream tournament definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean)
are reproduced in `Spider/Tournament.lean` with the module header relocated to
the first line. The git blob of the unmodified file is
`b092b9348375ba18f40a0f0fa5c600e965deb69e`.
`Challenge.lean` imports only Mathlib and contains the four definition blocks
used by the proof. `scripts/upstream.py` checks these blocks, both upstream
blobs and the restricted statement. `logs/upstream.log` records the comparison.

## Proof guide

1. **Build and count the tree.** In `Model` and `Graph`, adjoining an edge creates
   one new vertex. Each leg starts again at the centre and carries the number of
   edges *after* the first plus a direction bit. Forgetting the directions yields
   the undirected tree. In `Counting`, the uniform average of the adjacency
   constraints over all maps equals the upstream homomorphism density. Summing
   over a fresh leaf and iterating factors the result into leg contributions.
   The kernel $1+S$ is twice the tournament adjacency indicator off the diagonal
   and one on the diagonal. This relaxation gives an upper bound. The final
   transport uses a single relabeling for all hosts.

2. **Control a path.** With uniform averaging, let $d=S1$, $s=E(d^2)$ and
   $T(x,y)=S(x,y)-d(x)+d(y)$. The three-cycle inequality gives $s\le1/3$.
   Skew symmetry and Cauchy–Schwarz give a squared norm bound $1/2-s$ for $T$.
   Write $g_j=(J+S)^j1=\mu_j+h_j$ with $E h_j=0$.
   In `Potential`, the quantity
   $\mu_j^2+E(h_j^2)-2\mu_j E(dh_j)$ contracts by $1-s$. Thus
   $\mu_{j+1}\le\rho^j$ for $\rho=\sqrt{1-s}$.
   The four-step induction in `Variance` bounds the variance of
   $\rho^{2-l}g_l$ by $8s/3$, including length one.

3. **All outward.** The normalized factors lie in $[0,2]$ and have means at most
   one. The lemma `Spider.Kernel.cross` is in `Outward.lean`.
   It groups terms by the first two centered factors. The product mean is at most
   $1+(8s/3)(2^k-k-1)$. The common lemma `Kernel.absorb` uses
   $1+x\le e^x$ and $\rho^2=1-s$ to restore the powers for the original lengths.
   This yields the same sufficient condition as the binomial estimate in the notes.

4. **Alternating first edges.** Let $\lambda^4=1-s$, $B=T/\lambda$ and
   $a_j=\mu_j/\lambda^j$. For $s>0$, `VarMass` proves summability and
   $s\sum_j a_j\le(12/5)\lambda^2$. Skew symmetry makes odd moments zero.
   Only exponents divisible by four can contribute positively to the drop bound.
   `Drop` proves both finite and infinite bounds of $16/5$ for the sum of positive
   decreases. In `VarCoeff`, adding the running drops to $a_j$ gives a monotone
   sequence. Differences of two monotone sequences control the alternating
   coefficients, even for repeated lengths. `Variation` groups two terms at a
   time and proves the squared norm bound $64s$, treating $s=0$ directly.

5. **Restore the density.** On an even prefix, opposite signs cancel the degree
   term. The normalized product is bounded by $Y e^z$, where $z^2\le64s$,
   $Y=1$ in the even case, and $Y$ is the final outward leg in the odd case.
   The mixed moment is at most $8s$ or $(64/3)s$, respectively.
   `Exponential` bounds the secant of the exponential by using the hyperbolic
   identity and Mathlib's bound on the hyperbolic cosine. The product estimates
   $e^{40s}$ and $e^{54s}$ combine with $\lambda^{L-2k}$ to give the offsets
   160 and 216. All sums, inequalities and convergence arguments are checked in Lean.

## Reproduction

Use Lean **4.36.0** and Mathlib **v4.36.0** at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, matching the pinned Formal Conjectures
project. Python 3.11 or later is used for the auxiliary checks. The metadata
validator uses PyYAML and jsonschema. The archive excludes fetched dependencies
and compiled objects. From the directory containing this file, run

```bash
sha256sum --check SHA256SUMS
sha256sum --check audit/input.sha256
python3 scripts/layout.py
python3 scripts/metadata.py
python3 scripts/upstream.py
bash scripts/source_checks.sh
lake exe cache get
lake --wfail build
lake env python3 scripts/replay.py
python3 scripts/axioms.py
lake env python3 scripts/mutations.py
lake comparator
```

The metadata and upstream scripts accept local input paths for offline use.
For an archive-level check, run `python3 scripts/verify_archive.py /path/to/sidorenko-spider-trees.zip`.
It checks entry safety and manifest coverage, extracts to a new temporary directory,
then recomputes all file hashes and checks the Lean file limits. The manifest
covers every distributed file except itself.
The build includes the Challenge. Only that library disables the intentional
hole warning. Its eight holes are the comparison declarations. The Solution
does not import the Challenge. The allowed and observed dependencies of each
of the eight declarations are exactly `propext`, `Quot.sound` and
`Classical.choice`. Replay uses one leanchecker process per module. A development
run combining four modules exited with code 139. All modules passed individually.

The local Bubblewrap attempt stopped with
`bwrap: Can't create file /root: Read-only file system`.
The explicit local fallback `lake comparator --inadvisably-no-sandbox` accepted
the statements and proofs. A further run with
`lake comparator --inadvisably-no-sandbox --paranoid` also passed. Its log
records acceptance by the Lean paranoid checker, lean4lean, NanoDa, con-leche,
con-ron and the default Lean kernel. Both local comparisons lack sandbox isolation. The included
GitHub Actions workflow requires the sandbox and has no unsandboxed fallback.
It has not been run on GitHub. No remote repository, pull request or registry
submission was created.

The logs directory records the build, per-module replay, dependency audit,
source checks, schema check, negative tests and all three Comparator invocations.
The nine Lean mutations are applied in memory to the same proof text after
an unmodified positive control. Their rejection tests the supplied proofs,
without claiming that every altered proposition is false.

## Provenance and licensing

The supplied archive has 196,915 bytes and SHA256
`db98a19e0f47f3e6f9009d941c6f363e7ec5d00f2397080a840e46cfa78b3c75`.
The two Japanese proof notes, two certificates and six scripts under
`audit/spider` are unchanged inputs. Their comments about work still to be
formalized describe the original notes. They are retained as historical
evidence. The scripts are independent checks and do not supply Lean hypotheses.

The project owner's display name is used for attribution. The owner supplied
the mathematical material and directed the scope and verification. OpenAI
Codex agents developed and reviewed the Lean code, checks and documentation.
There has been no independent human peer review. The project is distributed
under the Apache License 2.0. The Formal Conjectures authors' copyright
notice is retained in both copies of their definitions.
