# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum arc count of a connected difference distance magic oriented graph on 11 vertices

## Original statement

    Determine the minimum number of arcs in a connected difference distance magic oriented graph (DDMOG) on exactly 11 vertices. Prove that a connected example with exactly 18 arcs exists and that every such connected graph has at least 18 arcs. Compare this minimum with $MS(11)=17$, the minimum for 11-vertex DDMOGs with no isolated vertices in Theorem 1.14 and Table 2. The connected minimum is larger by one arc.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1, DOI 10.48550/arXiv.2611.10196. The two clauses of Question 1.15 at order 11, §1.2, p. 5. The preceding paragraph reports that the authors found no connected example attaining $MS(11)$.

## Definitions and assumptions

    The graph is an orientation of a finite simple graph. Connectedness and isolated vertices refer to the underlying undirected graph. A difference distance magic labeling is a bijection $f:V\to\{1,\ldots,11\}$ such that every vertex has the same integer weight $w_f(v)=\sum_{u\to v}f(u)-\sum_{v\to u}f(u)$. Count every directed arc once.
