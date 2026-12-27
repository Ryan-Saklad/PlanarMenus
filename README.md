# How Many Menus Determine a Ranking Distribution?

Self-contained Lean 4 formalization of exact whole-menu, scalar, and configuration-independent
menu counts, report-graph connectivity and nullity, sharp shortest-path prediction error, exact
clipped total-variation error moduli, and difference-constraint interval bounds for planar
linear-score ranking laws.

## Mathematical Overview

Let $I$ be a finite set of $n \ge 2$ labeled alternatives with known distinct planar locations
$f_i \in \mathbb{R}^2$. A random direction $w \in \mathbb{R}^2$ ranks alternatives by decreasing
linear score $f_i \cdot w$, with ties having probability zero. Each scalar report gives one
menu winner probability $p(i \mid M)$; a whole menu gives all winner probabilities on $M$ at once.
Write $m$ for the number of distinct unoriented tie lines and $N = 2m$ for the number of ranking
sectors around the unit circle.

1. **Theorem 1 (Whole menus, `whole_menu_upper`, `whole_menu_adaptive_lower`):** For every
   configuration of $n \ge 2$ distinct planar points (allowing parallel chords and collinearities),
   a fixed list of at most $\lceil n^2 / 2 \rceil$ pairs and triples ($1$ for $n = 2$, $4$ for
   $n = 3$) identifies the complete ranking law over all measurable strict-score populations.
   Conversely, on any strictly convex configuration with no parallel chords, witnessed for every
   $n$ by the dyadic parabola $(2^i, 4^i)$, even an adaptive design using menus of unrestricted
   size requires at least this many whole-menu queries on every strictly positive sector law.
2. **Lemma 2 (Sector representation, `sector_representation`):** The $2m$ sectors yield distinct
   strict orders in bijection with strict directions, every probability vector on sectors is
   realized by a Borel probability measure on $\mathbb{R}^2$ with almost surely strict scores,
   and every nonempty winner event on a nonsingleton menu is a circular arc $[u, v)$ equal to a
   binary or ternary winner event from that menu.
3. **Theorem 3 (Identification from arbitrary reports, `graph_identification_criterion`):**
   Form the undirected report graph $G$ on the $2m$ tie rays with an edge $uv$ for each reported
   arc $[u, v)$. A list of scalar reports identifies the ranking law over all strict-score Borel
   measures on $\mathbb{R}^2$ (and over all finite sector vectors) if and only if $G$ is
   connected; disconnection admits two disjoint-support laws with identical reports, and the
   kernel dimension of zero-sum report-preserving perturbations equals $c - 1$ when $G$ has $c$
   components (using the circular-ones incidence transformation of Bartholdi, Orlin, and Ratliff
   1980 and Eisenbrand et al. 2008).
4. **Corollary 4 (Exact scalar cost, `exact_scalar_cost`):** Even adaptively over strictly
   positive laws, identification requires at least $2m - 1$ scalar reports. A fixed list of $m$
   binary reports and $m - 1$ ternary reports all containing a prescribed anchor attains $2m - 1$
   with report-graph diameter at most $9$.
5. **Lemmas 5 and 6 (Cost of connectivity and pairs and triangles, `cost_of_connectivity`,
   `convex_pairs_and_triangles`):** Weighting the $n(n - 1)$ directed polygon rays by their
   forward gaps generalizes the connected-hypergraph inequality to $(n - 1) L \ge n^2(n - 1)/2 - 1$,
   and an explicit cyclic family of pairs and triangles attains the exact bound.
6. **Theorem 7 (Universal lists of small menus, `universal_small_menus`):** For $n \ge 2$ and
   $B = \binom{n}{2}$, a fixed list of pairs and triples identifies the ranking law for every
   planar configuration if and only if it contains all $B$ pairs and its triples form a connected
   covering of the pairs. The exact minimum size is $B + \lfloor B / 2 \rfloor = B + \lceil (B - 1) / 2 \rceil$,
   where the connected covering count $\lceil (B - 1) / 2 \rceil$ is due to Chappelon, Knauer,
   Montejano, and Ramírez Alfonsín (2015, Theorem 3.2) and is verified in Lean.
7. **Theorem 8 (Sharp error for one prediction, `sharp_prediction_error`):** When $G$ is
   connected and observed arc shares differ by at most $\varepsilon$, any target arc $[u, v)$
   changes by at most $d_G(u, v) \varepsilon$; for every fixed strictly positive sector vector
   and all sufficiently small $\varepsilon > 0$, equality is attained by another strictly positive
   sector vector.
8. **Proposition 9 (Error for the whole ranking law, `whole_law_tv_error`):** The maximum total
   variation distance at report error $\varepsilon \ge 0$ is $\min(1, C(G) \varepsilon)$ with
   $m \le C(G) \le \frac{1}{2} \sum_x d_G(x, \operatorname{next}(x))$. With all pairs and triples
   (and equivalently with all larger menus), graph diameter is at most $4$, consecutive ray
   distance is at most $3$, and $m \le C(G) \le 3m$. Diameter $4$ is attained on every strictly
   convex nonparallel configuration with $n \ge 4$, and both distances $3$ and $4$ are attained
   together on the four-point dyadic parabola $(2^i, 4^i)$.
9. **Corollary 10 (Sharp bounds from one table, `sharp_interval_bounds`):** Applying the
   difference-constraint characterization of Dechter, Meiri, and Pearl (1991) to cyclic
   cumulative masses, an incomplete or interval-valued table of scalar winner reports is feasible
   if and only if empty arcs permit $0$ and the difference-constraint graph has no negative closed
   walk of length at most $N$, and when feasible the possible probabilities of $[u, v)$ form
   precisely $[b_{uv} - D(v, u), b_{uv} + D(u, v)]$.

## Key Literature Context

- J. Chappelon, K. Knauer, L. P. Montejano, and J. L. Ramírez Alfonsín, *Connected covering
  numbers*, J. Combin. Des. 23:534–549, 2015 (Theorem 3.2; introduced by D. Forge and
  J. L. Ramírez Alfonsín, Discrete Math. 187:109–121, 1998).
- R. Dechter, I. Meiri, and J. Pearl, *Temporal constraint networks*, Artificial Intelligence
  49:61–95, 1991 (Theorems 3.1 and 3.3, Corollary 3.5).
- J. J. Bartholdi III, J. B. Orlin, and H. D. Ratliff, *Cyclic scheduling via integer programs
  with circular ones*, Oper. Res. 28(5):1074–1085, 1980; F. Eisenbrand, G. Oriolo, G. Stauffer,
  and P. Ventura, *The stable set polytope of quasi-line graphs*, Combinatorica 28:45–67, 2008.
- J. E. Goodman and R. Pollack, *On the combinatorial classification of nondegenerate
  configurations in the plane*, J. Combin. Theory Ser. A 29:220–235, 1980; S. Felsner and
  J. E. Goodman, *Pseudoline arrangements*, Handbook of Discrete and Computational Geometry,
  3rd ed., Ch. 5, 2017.
- R. Pinchasi and O. Yerushalmi, *Covering the edges of a complete geometric graph with convex
  polygons*, Discrete Comput. Geom. 72:957–974, 2024; A. Martinsson and R. Steiner,
  Combin. Probab. Comput. 34:151–157, 2025 (Observation 2.4).
- J. Apesteguia, M. A. Ballester, and J. Lu, *Single-crossing random utility models*,
  Econometrica 85:661–674, 2017 (Proposition 1); J. Apesteguia and M. A. Ballester,
  J. Econ. Theory 211:105674, 2023; H. Petri, Games Econ. Behav. 138:311–320, 2023.
- H. D. Block and J. Marschak (1960), J.-C. Falmagne (JMP 1978), S. Barberà and P. K. Pattanaik
  (Econometrica 1986), D. McFadden and M. K. Richter (1990), P. C. Fishburn (1998), S. Fiorini
  (JMP 2004), Y. Kitamura and J. Stoye (Econometrica 2018), C. Turansick (JET 2022;
  arXiv:2610.20441v1, 2026), C. P. Chambers and C. Turansick (GEB 2025), and P. Caradonna and
  C. Turansick (arXiv:2602.19950v1, 2026).
- A. Constantinescu and R. Wattenhofer (IJCAI 2022), F. Chierichetti, R. Kumar, and A. Tomkins
  (SODA 2018), F. Chierichetti et al. (NeurIPS 2024), U. Kumar (arXiv:2610.10207, 2026),
  R. Dutta, Y. Masatlioglu, and X. Mu (SSRN 6177358, 2026), J. Nunley (Hexagon 2612.05513v1,
  2026), and R. Saklad (Hexagon 2612.06816v2, 2026).
- P. Camion (C. R. Acad. Sci. Paris 249, 1959), M. DeVos (*Directed graphs*, Theorem 5.13), and
  F. Lazarus (*Linear embeddings*, Theorem 1.1, Eq. (2), 2020).

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib with no external third-party Lean
dependencies:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all eleven formal theorems
  covering every numbered result in the manuscript.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.
- Related independent Lean formalizations include Arthur Ramos's Falmagne-Block-Marschak proof in
  [Arthur742Ramos/falmagne-block-marschak-lean](https://github.com/Arthur742Ramos/falmagne-block-marschak-lean/tree/e6078b9b11af9010386207890fb79b792617e65e)
  and Ryan Saklad's unrestricted parity ambiguity proof in
  [Ryan-Saklad/WhichStep](https://github.com/Ryan-Saklad/WhichStep/blob/094cda3082bed1192129ca1766a666bcdb622c9c/WhichStep/Basic/Choice.lean).
  No external Lean code is copied or vendored.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
