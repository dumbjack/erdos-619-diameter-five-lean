# Erdős Problem 619 — Diameter-5 Upper Bound (`Erdos619.erdos_619.variants.h_five_le`)

A Lean 4 formalization of the Erdős–Gyárfás–Ruszinkó (1998) upper bound
$$h_5(G) \le \frac{n - 1}{2}$$
for every connected triangle-free graph $G$ on $n$ vertices, corresponding to `Erdos619.erdos_619.variants.h_five_le` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/619.lean).

## Formalized Statement

- **Target theorem**: `Erdos619.erdos_619.variants.h_five_le`
  ```lean
  theorem erdos_619.variants.h_five_le {V : Type*} [Fintype V]
      (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
      (minNewEdges 5 G : ℝ) ≤ (Fintype.card V - 1) / 2
  ```
- **Shared definition**: `Erdos619.minNewEdges`

## Proof Summary

1. **Singleton case ($n = 1$)**: Every connected graph on 1 vertex has extended diameter $0 \le 5$, so `minNewEdges 5 G = 0`.
2. **Small dominating set ($n \ge 2$)**: Take a maximum-cardinality independent set $I \subseteq V$. Both $I$ and $I^c$ are nonempty dominating sets of $G$, so the smaller of the two gives a nonempty dominating set $S \subseteq V$ with $|S| \le \lfloor n / 2 \rfloor$.
3. **Diameter-3 subset closure**: By strong induction on $|S|$, for any finite triangle-free graph $G$ and nonempty $S \subseteq V$, there exists a triangle-free supergraph $H \ge G$ with `H.edist u v ≤ 3` for all $u, v \in S$ and at most $|S| - 1$ added edges:
   - Fix $s_0 \in S$ and greedily add edges $s_0 t$ for $t \in S \setminus \{s_0\}$ whenever the current distance is $\ge 3$ (which never creates a triangle).
   - Partition $S \setminus \{s_0\}$ into $S_1$ (distance $\le 1$ from $s_0$) and $S_2$ (distance $= 2$ from $s_0$), spending at most $|S_1|$ edges, and recurse on $S_2$.
4. **Conclusion**: Since $S$ dominates $G$ (hence $H$), every pair $u, v \in V$ satisfies `H.edist u v ≤ 1 + 3 + 1 = 5`, so `H.ediam ≤ 5` and
   $$\mathrm{minNewEdges}(5, G) \le |S| - 1 \le \lfloor n / 2 \rfloor - 1 \le \frac{n - 1}{2}.$$

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **`Solution.lean`**: compiles cleanly with 0 errors, 0 warnings, and 0 `sorry`, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`Challenge.lean`**: retains the declaration `sorry` placeholder per Palomar Comparator specification and matches `Solution.lean` with 0 `pp.all` diff.

## Reference

- P. Erdős, A. Gyárfás, and M. Ruszinkó, *How to decrease the diameter of triangle-free graphs*, Combinatorica **18** (1998), 493–501.
- [erdosproblems.com/619](https://www.erdosproblems.com/619)

## AI Contribution Disclosure

Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.
