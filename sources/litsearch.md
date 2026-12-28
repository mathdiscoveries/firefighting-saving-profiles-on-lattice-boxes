# Search log

> This package omits the external scripts described here.

Claim: A sharp classification of saving profiles for unrestricted firefighting on lattice boxes
Written with the external script (the literature-search skill).

## Restatements

### Restatement A (Discrete Vertex Isoperimetry & Extremal Set Theory on Lattice Products)
In a finite $d$-dimensional discrete box $Q_n = \prod_{i=1}^d \{0,\dots,N_{i,n}-1\}$ with $N_{i,n}/n \to a_i$ ($a_1,\dots,a_m>0$, $a_{m+1}=\dots=a_d=0$, $1 \le m \le d$), any saved vertex set $E_n$ in an unrestricted firefighting strategy starting at $s_n$ ($s_n/n \to z$) is separated from the fire by defended vertices placed before arrival, with cumulative budget $M_n^{-1}\sum_{t=0}^{\lfloor un\rfloor} g_n(t) \to F(u)$ ($M_n \to \infty$, $n M_n = o(|Q_n|)$). Rescaling the box by $T_n$ solving $V_n(T_n)/T_n = M_n$ (with $N_{i,n}/T_n \to \alpha_i \in [0,\infty]$), the discrete vertex-isoperimetric profile of initial segments of the simplicial order in $Q_n$ converges to $V(r)$ and $A(r) = V'(r)$, with local corner/face envelope $H_q(b) = 2^q V(A^{-1}(b/2^q))$ at points $x \in Q$ having $q(x)$ interior macroscopic coordinates. The claim classifies all weak subsequential limits of $(T_n M_n)^{-1}\sum_{v\in E_n}\delta_{v/n}$ over escaping sequences ($|B_{u_n}|/(T_n M_n) \to \infty$, $u_n=o(n)$) as purely atomic measures $\sum_i H_{q(x_i)}(b_i)\delta_{x_i}$ with $\sum_{i:\|x_i-z\|_1\le r} b_i \le F(r)$, with sharp maximum $H_0(F(R))$ attained at a single farthest corner. Search lead: vertex isoperimetric inequality on grids, simplicial order, Bollobás–Leader, discrete box boundary minimization.
- Search executed: `scholar` (Serper) with query `vertex isoperimetric inequality simplicial order Cartesian product paths grid boundary` (10 results returned: including *How to cool a grid* (2026) and discrete isoperimetric papers; no firefighting saving-profile classification found).

### Restatement B (Deterministic Contagion Control, Surviving Rate, & Measure-Valued Scaling Limits on Finite Grids)
For deterministic discrete-time fire/epidemic spread from a single source $s_n$ on $Q_n = \prod_{i=1}^d P_{N_{i,n}}$ with time-dependent defense allowance $g_n(t)$ (or constant $k$ firefighters per turn, $1 \le k \le d+f-2$, $d \ge 3$, $n^2 = o(|Q_n|)$), the empirical measure of unburnt vertices $(T_n M_n)^{-1}\sum_{v\in E_n}\delta_{v/n}$ over escaping strategies has weak cluster points given exactly by countable sums of point masses $\sum_i H_{q(x_i)}(b_i)\delta_{x_i}$ subject to the cumulative arrival-time budget $\sum_{\|x_i-z\|_1\le r} b_i \le F(r)$. In particular, for constant $k \le d+f-2$ all strategies escape, $S_n = (H_0(kR)+o(1))T_n n = (1+o(1))|\{v\in Q_n:\sum_i v_i \le h_n\}|$, exact containment thresholds hold at $k=d+f-1$ and $k \ge d+f$, and thin 3D slabs $P_n \times P_n \times P_{w_n}$ ($w_n \to \infty$, $w_n=o(n)$, $k=1$) exhibit an explicit crossover $S_n \sim n^{3/2}\Lambda_b(w_n/\sqrt{n})$. Search lead: firefighter problem on finite grids, surviving rate of $P_n \times P_n \times P_n$, fire containment on $d$-dimensional grids, scaling limit of saved vertices.
- Search executed: `core` with query `firefighter problem finite d-dimensional grid surviving rate saved vertices` (initial attempt at 22:53:15Z hit HTTP 429; retry at 22:53:50Z succeeded with 10 results returned, including Gavenčiak–Kratochvíl–Prałat 2014, Dyer–Martinez-Pedroza–Thorne 2017, and Wagner 2021 survey; no saving-profile classification or sharp $P_n^3$ asymptotic found).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-26T22:52:14Z | arxiv |  |  | firefighter grid "P_n" OR "lattice" OR "box" saved | 2 | 2 | records/20261226T225214Z-arxiv-firefighter-grid-p-n-or-lattice-or-box-s.json |
| 2026-12-26T22:52:25Z | hexagon |  |  | firefighter problem finite grid surviving rate saved vertices | 0 | 0 | records/20261226T225225Z-hexagon-firefighter-problem-finite-grid-survivin.json |
| 2026-12-26T22:52:31Z | datacite |  |  | (Develin OR Hartke OR Wang OR Moeller) AND (firefighter OR "fire containment" OR "fire control") | 23 | 10 | records/20261226T225231Z-datacite-develin-or-hartke-or-wang-or-moeller-and.json |
| 2026-12-26T22:53:00Z | oeis |  |  | firefighter grid | 0 | 0 | records/20261226T225300Z-oeis-firefighter-grid.json |
| 2026-12-26T22:53:05Z | scholar |  | novelty | vertex isoperimetric inequality simplicial order Cartesian product paths grid boundary |  | 10 | records/20261226T225304Z-scholar-vertex-isoperimetric-inequality-simplici.json |
| 2026-12-26T22:53:50Z | core |  | novelty | firefighter problem finite d-dimensional grid surviving rate saved vertices | 33733364 | 10 | records/20261226T225350Z-core-firefighter-problem-finite-d-dimensional.json |
| 2026-12-26T22:54:03Z | arxiv |  |  | "three-dimensional grid" firefighter OR "P_n" firefighter saved | 0 | 0 | records/20261226T225403Z-arxiv-three-dimensional-grid-firefighter-or-p.json |
| 2026-12-26T22:54:07Z | arxiv |  |  | "d-dimensional" firefighter grid containment | 3 | 3 | records/20261226T225407Z-arxiv-d-dimensional-firefighter-grid-containme.json |
| 2026-12-26T22:54:31Z | arxiv |  |  | firefighter slab OR "multi-layered" grid | 0 | 0 | records/20261226T225431Z-arxiv-firefighter-slab-or-multi-layered-grid.json |
| 2026-12-26T22:55:34Z | arxiv |  |  | three-dimensional grid firefighter | 0 | 0 | records/20261226T225534Z-arxiv-three-dimensional-grid-firefighter.json |
| 2026-12-26T22:55:44Z | arxiv |  |  | d-dimensional grid firefighter | 3 | 3 | records/20261226T225544Z-arxiv-d-dimensional-grid-firefighter.json |
| 2026-12-26T22:55:57Z | arxiv |  |  | three-dimensional slab firefighter | 0 | 0 | records/20261226T225557Z-arxiv-three-dimensional-slab-firefighter.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | arxiv | https://arxiv.org/pdf/math/0409195 | Fire Containment in Grids of Dimension Three and Higher (arXiv:math/0409195) | relative | Theorem 6 (PDF p. 8) proves 2d-1 firefighters are needed to contain a single-vertex outbreak in L^d (d>=3); Theorem 10 (PDF pp. 10-11) proves that on P_n x P_n x P_n with 1 firefighter the maximum saved vertices grows at most as O(n^2) (so the saved proportion goes to 0), noting Wang and Moeller's Omega(n^{3/2}) corner-firewall lower bound and leaving the optimal order between O(n^{3/2}) and O(n^2). |
| C2 | arxiv | https://arxiv.org/pdf/1101.0964 | Bandwidth and pathwidth of three-dimensional grids (arXiv:1101.0964) | relative | Theorem 2.5 and Corollary 2.6 (PDF p. 3) use the simplicial order vertex-isoperimetric theorem of Bollobas-Leader and Moghadam to determine bandwidth, pathwidth, and vertex boundary width of three-dimensional and elongated multi-dimensional grids; no firefighting process or saving-profile measure is studied. |
| C3 | arxiv | https://arxiv.org/pdf/2612.06458 | How to Cool a Grid (arXiv:2612.06458) | relative | Abstract and Section 1 (PDF pp. 1-2) determine the cooling number CL(P_m box P_n) and CL(H box P_n) on Cartesian grids using simplicial-order vertex isoperimetry; graph cooling maximizes rounds until full propagation with one new source per round and involves no firefighters, barriers, or saving profiles. |
| C4 | arxiv | https://arxiv.org/pdf/2105.03759 | Multi-layered planar firefighting (arXiv:2105.03759) | relative | Theorem 1 (PDF p. 1) proves the critical constant protection rate C(Z^2 box [h]) = 3h/2 (and 3h for strong horizontal adjacency) to contain arbitrary finite fires on infinite multi-layered planar grids of fixed height h; it does not study finite boxes Q_n, escaping-fire saving profiles, or growing slab thickness w_n -> infinity. |
| C5 | arxiv | https://arxiv.org/pdf/1305.7076 | Firefighting on square, hexagonal, and triangular grids (arXiv:1305.7076) | relative | Theorem 1 and Conjecture 2 (PDF pp. 1-3) prove 5/8 + o(1) <= rho(P_n box P_n) <= 67243/105300 + o(1) for the surviving rate of 2D square grids with 1 firefighter and surviving rate 1/4 on infinite Z^2; 2D grids with k=1 violate n*M_n = o(\|Q_n\|) and the paper does not study d>=3 boxes or saving-profile weak limits. |
| C6 | web | https://combinatorialpress.com/article/jcmcc/Volume%20041/vol-041-paper%203.pdf | Wang and Moeller, Fire control on graphs, J. Combin. Math. Combin. Comput. 41 (2002), 19–34. | relative | Theorems 2.1, 2.2, 3.3, Conjecture 3.1, and Theorem 4.4 (PDF pp. 5, 7-9, 15; journal pp. 23, 25-27, 33) compute MVS(P_3 x P_3 x P_n,(1,1,1))=9n-33 and MVS(P_n x P_n,(1,1))=n^2-n, conjecture lim_{n->infty} R(P_n x P_n x P_n,v)=0, and prove containment in two steps with r-1 firefighters in r-regular graphs; no sharp asymptotics on P_n^3 or saving-profile classification. |
| C7 | zbmath | https://api.zbmath.org/v1/document/4208117 | Compressions and isoperimetric inequalities — Bollobás and Leader, J. Combin. Theory Ser. A 56 (1991), 47–62. | relative | zbMATH review Zbl 0731.05043 (https://api.zbmath.org/v1/document/4208117): The simplicial order on \(Z^ n_+\) is given by: \(x<y\) if either \(\Sigma x_ i<\Sigma y_ i\), or \(\Sigma x_ i=\Sigma y_ i\) and for some j, \(x_ j>y_ j\) and for all \(i<j\), \(x_ i=y_ i\). Proves simplicial-order vertex-isoperimetric inequalities for Z_+^n and [k]^n, not firefighting. |
| C8 | zbmath | https://api.zbmath.org/v1/document/736286 | Isoperimetric problems in discrete spaces — Bezrukov, Isoperimetric problems in discrete spaces (1994). | relative | zbMATH review Zbl 0818.05061 (https://api.zbmath.org/v1/document/736286): The paper is a survey of results concerning isoperimetric problems. The problem is to characterize the sets with smallest boundary and largest set of inner points with respect to some (usually the Hamming) metric. Survey of static discrete isoperimetric problems, not firefighting. |
| C9 | arxiv | https://arxiv.org/pdf/1907.07450.pdf | Online Firefighting on Grids (arXiv:1907.07450) | relative | Theorems 1 and 2 (PDF pp. 3, 5) give sufficient conditions (such as sum_{i=1}^N f_i >= 4N with eventually f_i >= 1) for online containment of a fire on the infinite 2D square grid Z^2; does not study finite d-dimensional boxes, escaping fires, or saving profiles. |
| C10 | arxiv | https://arxiv.org/pdf/2204.01908.pdf | Firefighting with a Distance-Based Restriction (arXiv:2204.01908) | relative | Abstract and Sections 1-2 (PDF pp. 1-5) introduce distance-d movement-restricted firefighting on infinite 2D grids (square, strong, hexagonal) and conjecture two distance-2 firefighters cannot contain a fire on Z^2; does not study unrestricted firefighting on finite d-dimensional lattice boxes. |
| C11 | mathdisc | mathdisc:arxiv-2204-01908-firefighting-with-a-distance-ba-disprove | King-Move Obstructions, Cardinal-2-Jump Lower Bounds, Spiral Endpoint Thresholds, and Geodesic-Sphere Refutation for Distance-2 Firefighting on the Infinite Square Grid | relative | Parent mathdisc finding (README.md and finding.json, Theorems 1-4) proves partial progress on Burgess-Marcoux-Pike Conjectures 3.6-3.7 for king-move and distance-2 firefighting on the infinite 2D square grid; does not address unrestricted firefighting on finite d-dimensional boxes Q_n, saving-profile weak limits, or thin-slab crossovers. |

## Unavailable

- core: the external script exit 4 at 2026-12-26T22:53:15Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-26T22:54:15+0000)"

## Not searched

- Paywalled journal full texts and print conference proceedings (specifically the full PDF of Bollobás and Leader, *J. Combin. Theory Ser. A* 56 (1991), 47–62, and Bezrukov, *Bolyai Soc. Math. Stud.* 3 (1994), 59–91; both were evaluated via their official zbMATH Open review records Zbl 0731.05043 and Zbl 0818.05061).
- Unindexed seminar notes, unpublished preprints, and non-digitized print monographs or theses outside arXiv, Google Scholar, CORE, DataCite, and OEIS.
