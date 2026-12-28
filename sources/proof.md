# Saving profiles for unrestricted firefighting on boxes

We prove the entire assertion. The argument first puts an upper bound on
savings in a small macroscopic rectangle using only defenses placed nearby
by a specified time. The time is important because a bound using all eventual
defenses would give no control for general schedules. We then identify the
limits, realize them, and prove the extra growth needed at constant strength.

Write \(\mathbb N_0=\{0,1,\ldots\}\), \(\|\,\cdot\,\|=\|\,\cdot\,\|_1\).
We use the hypotheses and notation of the question, suppressing \(n\) in
\(N_i,s,T,M\) and writing \(W=|Q_n|,\ P=TM\). All arguments about limits
also apply along arbitrary infinite subsequences with the stated hypotheses.
Write \(D_t\) for all defenses through turn \(t\), \(D_{-1}=\varnothing\).
For closed graph neighborhoods \(N[X]\), the process is exactly
\[
 B_0=\{s\},\qquad B_{t+1}=N[B_t]\setminus D_t .
\]
Burnt sets increase, each burnt vertex at time \(t\) has distance at most
\(t\) from \(s\), and a path of length \(l\) starting in \(B_t\) and missing
\(D_{t+l}\) has endpoint in \(B_{t+l}\), all by induction. Graph distance
in each box equals the norm distance by changing coordinates in order.

Put \(\rho_x=\|x-z\|\), so \(R=\sum_{i\le m}\max(z_i,a_i-z_i)>0\)
with equality in the distance bound exactly at farthest corners.
Fix \(L=\sum_{i\le m}a_i+m+6\) and \(C=F(L)+1\).
Through time \(\lfloor Ln\rfloor\) there are at most \(CM\) placements for
large \(n\). Through any nonnegative time \(o(n)\) even the total allowance
is \(o(M)\), by comparison with the allowance through \(\lfloor un\rfloor\)
and then taking \(u\downarrow0\).

## 1. Volume and boundary scales

For a box \(U\) with side lengths \(l_i\) in vertices, let \(l_{(1)},l_{(2)}\)
be the largest and second largest, counting ties. Define
\[
 p_U(t)=\prod_i\min(t,l_i),\quad
 r_U(v)=\min\{t\ge1:p_U(t)\ge v\},\quad
 j_U(v)=v/r_U(v)\quad (1\le v\le |U|).
\]
The product increases strictly up to \(l_{(1)}\) and is constant thereafter,
so \(p_U(r_U(v))=v\). On \([1,l_{(1)}]\), \(p_U(t)/t\) is the product
with one longest factor omitted. It increases strictly up to \(l_{(2)}\)
and then equals \(|U|/l_{(1)}\). In particular \(j_U\) is nondecreasing.
If \(U'\subset U\) is a box, then \(p_{U'}\le p_U\), hence
\(r_{U'}\ge r_U\) and \(j_{U'}\le j_U\) on the common domain.

For \(1\le t\le \lambda t\le l_{(1)}\), the product grows by a factor
between \(\lambda\) and \(\lambda^d\), and by at least \(\lambda^2\)
if \(\lambda t\le l_{(2)}\), by counting unsaturated factors. Thus
\[
 r_U(2v)\le 2r_U(v),\qquad r_U(v/2)\le 2^{-1/d}r_U(v)                 \tag{1}
\]
whenever both arguments of the respective inequality are in the domain.
Indeed the ratio of the volumes at the two inverse radii is two.

For \(U=Q_n\), \(p_U=V_n\). We have \(N_{(1)}=O(n)\) and
\(W/(N_{(1)}M)\to\infty\). Thus for large \(n\) the ratio \(V_n(t)/t\)
rises from \(1<M\) to more than \(M\) by \(N_{(2)}\), giving its first
solution \(1<T<N_{(2)}\). Moreover
\[
 T\ge M^{1/(d-1)},\qquad
 (N_{(2)}/T)^{d-1}\ge W/(N_{(1)}M)\longrightarrow\infty.
\]
Consequently \(T\to\infty,\ T=o(n),\ P=V_n(T)=o(W)\). Compactness of the
extended half-line gives simultaneous subsequential side limits. At least
two such limits are infinite, since otherwise the second largest ratio
would be bounded. All macroscopic sides have infinite ratio.

A patch is a subbox retaining all sides \(i>m\) in full and having lengths
at least \(\theta n\) in the first \(m\) coordinates for some fixed
\(\theta>0\). Uniformly over these patches \(U\), for any fixed \(K\ge1\)
and all sufficiently large \(n\),
\[
 j_U(v)\ge KM\quad(K^dP\le v\le |U|).                                  \tag{2}
\]
Indeed \(p_U(T)=P\) and \(KT\) lies below the second largest patch side.
For \(m=1\) this uses \(N_{(2)}/T\to\infty\) for the largest thin side.
Now \(p_U(KT)\le K^dP\) and \(p_U(KT)/(KT)\ge KM\), proving (2).
Also \(|U|\) is bounded below by a positive constant times \(W\), and
\(r_U(v)=o(n)\) whenever \(1\le v=o(W)\). For each fixed
\(0<\epsilon<\theta\), all thin sides eventually fit within \(\epsilon n\),
so \(p_U(\epsilon n)=(\epsilon n)^m\prod_{i>m}N_i\) is bounded below by
a positive multiple of \(W\).

## 2. Corner counts and strict efficiency

Write \(C_n(h)\) and \(L_n(h)\) for the counts in \(Q_n\) of coordinate
sum at most \(h\) and exactly \(h\), respectively, zero for negative \(h\).
Choose distinct \(a,b\in I\) with \(\alpha_a=\alpha_b=\infty\).
Write \(c=\prod_{i\in I}\min(1,\alpha_i)\). For \(J=I\) or \(I\setminus\{a\}\)
let \(\Phi_J(r)\) be the unnormalized truncated simplex volume with those
indices. On bounded radius intervals these volumes are continuous in radius
and in positive side cutoffs, including infinite cutoffs. Indeed one can
truncate all cutoffs above the radius range, and the indicators converge
almost everywhere off finitely many hyperplanes in a fixed bounded box.
This works at zero as \(|J|\ge1\), taking volume zero for negative radii.
Integration in coordinate \(a\) gives
\[
 V(r)=c^{-1}\int_0^r\Phi_{I\setminus\{a\}}(u)\,du,\qquad
 A(r)=c^{-1}\Phi_{I\setminus\{a\}}(r).
\]
Thus \(A(0)=0\) including the right derivative convention. For any two
radii \(r<r'\), choosing coordinate \(b\) in a subinterval strictly between
them and all other remaining coordinates sufficiently small yields a set of
positive volume in the difference. Allowing \(b\) to run up to \(r-D\)
and the others up to \(\min(1,\alpha_i)\) shows unboundedness. Thus both
\(A\) and \(V\) are continuous strictly increasing bijections onto
\([0,\infty)\).

For every integer sequence \(h/T\to r\ge0\) we have
\[
 C_n(h)/P\to V(r),\qquad L_n(h)/M\to A(r).                              \tag{3}
\]
To see this let \(Z=I^c,\ p=\prod_{i\in Z}N_i,\ e=\sum_{i\in Z}N_i=o(T)\).
For fixed values in \(Z\), the remaining sum cutoff is between \(h-e\)
and \(h\). In coordinates \(J\) as above, unit half-open cubes based at
the counted integer points of sum at most \(h'\) cover the continuous
region with bounds \(N_i\) and sum cutoff \(h'\) up to null faces, by
rounding down. They lie in the region with cutoff \(h'+|J|\).
After division by \(T^{|J|}\) the two volumes tend to \(\Phi_J(r)\)
for either extreme cutoff \(h'\), since the scaled bounds are \(N_i/T\).
Use \(J=I\) for the ball. For the layer, eventually \(h<N_a\), so every
choice of the other coordinates with sum at most \(h\) has exactly one
completion to sum \(h\). This uses \(J=I\setminus\{a\}\). Finally
\(P=(c+o(1))pT^D\), since each side of ratio zero is eventually below \(T\).
This proves (3), even for bounded thin sides. Also \(L_n(h)\) is
nondecreasing through \(h=N_{(1)}-1\) by incrementing a longest coordinate.

If a center is at an endpoint in every coordinate except \(q\) coordinates
where it has room at least \(h\) on both sides, its ball and sphere of
radius \(h\ge q\) have counts between \(2^q C_n(h-q)\) and \(2^q C_n(h)\),
and between \(2^q L_n(h-q)\) and \(2^q L_n(h)\), respectively. Absolute
displacements give the upper bounds. For the lower bounds increase each of
the \(q\) corresponding nonnegative coordinates by one and give it either
sign, using inward displacements on all remaining coordinates. The norm
increases by exactly \(q\), with no overlaps.

Define the inverse of \(H_q\) by
\[
 G_q(v)=2^q A(V^{-1}(v/2^q)).
\]
Both maps are increasing homeomorphisms. We will use
\[
 \phi(b)=H_0(b)/b\ \text{ strictly increasing for } b>0,\qquad
 \phi(0+)=0,\qquad H_q(b)=b\phi(b/2^q)\quad(b>0).                        \tag{4}
\]
Indeed the convex regions defining \(V\) satisfy
\((1-\lambda)K_r+\lambda K_s\subset K_{(1-\lambda)r+\lambda s}\).
The Brunn–Minkowski inequality for compact convex bodies implies concavity
of \(w=V^{1/D}\) on positive radii. Its derivative is positive since
\(A>0\), and nonincreasing by concavity. Thus \(A/V=Dw'/w\) is strictly
decreasing. Now \(\phi(A(r))=V(r)/A(r)\le r\) by integration of the
increasing \(A\), proving (4). In particular for any finite or countable
list of positive \(b_i\) with sum \(B<\infty\),
\[
 \sum_i H_{q_i}(b_i)\le H_0(B).
\]
For \(B>0\) each term is at most \(b_i\phi(B)\), strictly less if
\(b_i<B\) or \(q_i>0\). Hence equality requires a single term with \(q_i=0\).

## 3. Growth and erosion estimates independent of aspect ratio

For any box \(U\) and any cut into two nonempty sets, put \(v\) equal to
the smaller size. Each side contains at least \(c_d j_U(v)\) vertices
adjacent to the other side, where \(c_d=1/(d2^{d+3})\).

Indeed, let \(h=\lceil r_U(2v)\rceil\le4r_U(v)\) by (1). Around each
point \(p\) on the smaller side choose a subbox containing it, of lengths
\(\min(h,l_i)\). At least \(p_U(h)/2\) of its vertices belong to the other
side. For every such endpoint take the path from \(p\) changing coordinates
monotonically in fixed order. A vertex occurs on at most
\(2^d p_U(h)\,dh\) of these paths. There are at most
\(\prod_i(2\min(h,l_i)-1)\) displacements and, for each, at most \(dh\)
prefix displacements, each fixing the start for a given vertex. Each path
contains both ends of a crossing edge. Dividing the pair count by the
multiplicity proves the claim on both sides.

We record the time estimate explicitly. Put
\(C_d=2/[c_d(1-2^{-1/d})]\).
If a nondecreasing positive count grows by at least
\(c_d j_U(x)/2\) per step while at \(x\le |U|/2\) above or equal to a
starting threshold, then from any start there in that range it passes
half in at most
\[
 C_d r_U(|U|/2)+1+\log_2|U|
\]
steps. In intervals \([v,2v)\) starting at the initial value and doubling,
each step adds at least \(c_d v/(2r_U(v))\). The cost per interval is at
most \(2r_U(v)/c_d+1\), including the last truncated interval. Summing
uses the geometric estimate (1) backwards. For a nonincreasing count
starting at \(y\le |U|/2\) and falling by at least \(c_d j_U(x)/2\)
while at or above a threshold at least one, the time to fall strictly
below it is at most \(C_d r_U(y)+1+\log_2|U|\) if initially at or above it.
Use \((v/2,v]\) starting at \(v=y\) and halving, where
\(j_U(x)\ge v/(2r_U(v))\), giving the same cost and geometric sum.
If already beyond a target the corresponding time is zero. These bounds
need the recurrences only through the indicated time.

### Almost all vertices burn near their distance time

For any escaping sequence and each fixed \(0<\eta\le1\),
\[
 \#\{v\in Q_n:v\notin B_{\|v-s\|+\lfloor\eta n\rfloor}\}=o(W).             \tag{5}
\]
Choose \(K\ge1\) with \(c_dK\ge2C\), and choose \(\epsilon>0\) smaller than
\(\min_{i\le m}a_i/4\) with \((3C_d+m+1)\epsilon<\eta\).
Take a patch \(U\) of side \(\ell=\lceil\epsilon n\rceil\) in each
macroscopic direction, centering each interval at \(s_i\) up to rounding,
then shifting it minimally to fit. It contains \(B_{u_n}\) for large \(n\)
since \(u_n=o(n)\) and only physical faces can shorten the covered radius
below \(\ell/2-2\). This count exceeds \(K^dP\) by escape.

While \(x=|B_t\cap U|\le |U|/2\), the increase is at least
\(c_d j_U(x)-CM\), since each outside neighbor within \(U\) burns unless
defended. After half, for \(y=|U\setminus B_t|\ge K^dP\) the decrease is
at least \(c_d j_U(y)-CM\) by the same cut. In both cases (2) absorbs the
subtraction at cost of a factor two. The largest patch side is eventually
\(\ell\) and \(\log W=O(\log n)\). Both time estimates therefore yield
a time \(t_1\le 3C_d\epsilon n\) with fewer than \(K^dP\) unburnt vertices
in \(U\), within the time horizon for \(CM\).

Cover \(Q_n\) by translates \(U+w\) inside it, using no displacement in
thin coordinates. In each long direction use successive intervals of length
\(\ell\) from zero plus one ending at the last vertex. Only \(O_\epsilon(1)\)
translates are needed. For fixed \(w\) use the same shortest sequence of
steps from each \(p\in U\) to \(p+w\). Paths stay in the box and
\(t_1+\|w\|\le Ln\) for large \(n\). A defense belongs to at most
\(\|w\|+1\) paths because each prefix determines the start. Thus at most
\[
 K^dP+(\|w\|+1)CM=o(W)
\]
starts either were unburnt or have paths hitting a defense by that time.
This uses exactly \(nM=o(W)\), also when only one coordinate is macroscopic.
The remaining endpoints burn by \(t_1+\|w\|\), at most
\(\|p+w-s\|+3C_d\epsilon n+m\ell\) by the triangle inequality on the
first \(m\) coordinates. This proves (5) after summing over translates.

## 4. Sharp local boundary bound

For \(J\subset\{1,\ldots,m\}\) let \(\Gamma_J\) have coordinate lines
\(\mathbb Z\) in \(J\), rays \(\mathbb N_0\) in the other macroscopic
coordinates, and the original finite paths in every thin coordinate.
For a finite \(X\subset\Gamma_J\) put \(\beta(X)=|N[X]|-|X|\) in this
graph. Write \(b_n(k)\) for the minimum of this quantity for \(k\) points
in \(\Gamma_\varnothing\), with \(b_n(0)=0\).

**One-sided bound.** If \(k\ge1,\ C_n(h-1)\le k<C_n(h)\) and
\(h+1<\min_{i\le m} N_i\), then
\[
 b_n(k)\ge L_n(h).                                                       \tag{6}
\]
We use the classical vertex-isoperimetric theorem of Moghadam and of
Bollobás and Leader in the form of
[Otachi and Suda, Theorem 2.5, p. 3](https://arxiv.org/pdf/1101.0964#page=3).
For a finite product of paths of lengths in vertices ordered
\(2\le l_1\le\cdots\le l_r\), an initial segment ordered by increasing
coordinate sum, ties favoring the larger entry at the first differing
coordinate, minimizes the outside vertex boundary at its size. This
also minimizes the closed neighborhood, since size is fixed.

Given any candidate \(Y\), truncate the rays to common length larger
than \(h+2\) and every coordinate in \(N[Y]\), retaining its neighborhood.
Drop singleton factors and order the remaining lengths as stipulated.
The counts through layer \(h+1\) agree with \(Q_n\). The minimizing
segment contains all sums below \(h\) and a subset \(U\) of layer \(h\),
possibly empty. Here \(h\ge1\). Every vertex of layer \(h\) has a
predecessor in the segment, so the closed neighborhood contains all
sums through \(h\). It also contains \(U+e_i\) in layer \(h+1\) for
any one of the truncated rays. These \(|U|\) extra vertices compensate
exactly for the partial layer when subtracting \(k=C_n(h-1)+|U|\).
This proves (6).

**Centered compression and balance.** Let \(q=|J|,\ k=|X|,\ \beta=\beta(X)\).
There exist \(2^q\) nonnegative sizes \(k_\epsilon\) such that
\[
 \sum_\epsilon k_\epsilon=k,\qquad
 |k_\epsilon-k/2^q|\le q\beta/2,\qquad
 \beta\ge\sum_\epsilon b_n(k_\epsilon).                                  \tag{7}
\]
On each line parallel to a chosen \(j\in J\), replace a fiber of length
\(l\) by the first \(l\) entries \(I_l\) of \(0,1,-1,2,-2,\ldots\).
For \(l>0\) this interval enlarged by the two outer neighbors is
\(I_{l+2}\), while an empty fiber contributes nothing on its own line.
The neighborhood fiber consists of the enlarged fiber and copies of the
fibers on adjacent lines. Its original size is at least the maximum of
\(l+2\mathbf1_{l>0}\) and the adjacent lengths. After compression it
equals this maximum by nesting. Thus size is preserved and boundary
does not increase. Compression in \(j\) preserves previous compression
in \(j'\ne j\). With all other coordinates fixed, the \(j\)-fiber lengths
are nonincreasing in the enumeration of \(j'\), since membership for
each fixed \(j\)-value was initial in \(j'\). The new membership for a
fixed \(j\)-value is a threshold on these lengths, still initial.

After all compressions, split in each such coordinate into \(x_j\le0\)
and \(x_j\ge1\). Each induced part is isomorphic to the one-sided graph
by using \(-x_j\) and \(x_j-1\) respectively. The within-part outside
neighbors are disjoint subsets of the compressed outside boundary.
This proves the sum bound for the resulting counts. Parts differing
in one sign differ in count by at most the number of occupied lines
in that direction, since \(I_l\) splits into \(\lceil l/2\rceil\)
and \(\lfloor l/2\rfloor\). Each such line contributes two distinct
outer neighbors, so there are at most \(\beta/2\) lines. Changing at most
\(q\) signs bounds every pairwise difference by \(q\beta/2\), hence
also every deviation from the average. For \(q=0\) this is the single
part bound.

**Uniform consequence.** On any fixed compact interval of positive
values of \(k/P\),
\[
 \beta(X)/M\ \ge\ G_q(k/P)-o(1)                                         \tag{8}
\]
uniformly for all such \(X\). Otherwise take a sequence violating this
by a fixed amount and pass to \(k/P\to v>0\). Then \(\beta=O(M)\), so
(7) gives \(k_\epsilon/P\to v/2^q\) for every part. As \(P=o(W)\),
each part eventually admits a first \(h\) with \(C_n(h)>k_\epsilon\).
By (3), testing radii just below and just above
\(r=V^{-1}(v/2^q)>0\) shows \(h/T\to r\). In particular \(h=o(n)\)
and (6) applies. By (3) each minimum divided by \(M\) has lower limit
at least \(A(r)\). Summing gives \(2^q A(r)=G_q(v)\), a contradiction.

## 5. A local upper bound with a deadline

Let \(K=\prod_{i\le m}[c_i,d_i]\times\{0\}^{d-m}\subset Q\) be a closed
rectangle, possibly a point. Choose \(0<\eta\le1\) so that each interval
\([c_i-4\eta,d_i+4\eta]\) contains at most one endpoint of \([0,a_i]\).
Let \(J\) consist of the coordinates where it contains neither and put
\(q=|J|,\ \rho_K=\max_{x\in K}\rho_x\).
Write \(U(K,e)\) for the open set in \(\mathbb R^d\) defined by
\(c_i-e<y_i<d_i+e\) for \(i\le m\), and \(\overline U(K,e)\)
for its closure. Let \(P(e)=\{v\in Q_n:v/n\in\overline U(K,e)\}\).
Define
\[
 \tau=\lfloor(\rho_K+(m+3)\eta)n\rfloor,\quad
 D^*=|D_\tau\cap P(\eta)|,\quad \beta=D^*/M\le C.
\]
For every fixed \(\delta>0\), along an escaping sequence, eventually
\[
 |E_n\cap P(\eta/2)|/P\ \le\ H_q(\beta+\delta)+\delta.                   \tag{9}
\]

Indeed distances in \(P(\eta)\) are at most
\((\rho_K+m\eta)n+o(n)\), by clipping the first coordinates to \(K\)
and using the thin side lengths and \(s/n\to z\). By (5) at time
\(t_0=\lfloor(\rho_K+(m+2)\eta)n\rfloor\) at most \(o(W)\) points there
are unburnt. For \(0\le j\le l=\lfloor\eta n/2\rfloor\) let
\[
 P_j=P(\eta-j/n),\quad X_j=P_j\setminus B_{t_0+j},\quad y_j=|X_j|,
 \quad Z_j=\{v\in X_j:N_{Q_n}[\{v\}]\subset X_j\}.
\]
The patches decrease, and so do \(X_j\). Even clipped at a physical face,
each macroscopic interval retains at least \(\eta n/2-o(n)-2\) vertices,
since it can be clipped at only one end and the physical endpoints
divided by \(n\) converge to the prescribed ones. Thus all contain the
patch \(P_l\) with parameter \(\eta/3\).
Every actual neighbor of \(v\in P_{j+1}\) lies in \(P_j\), as the
defining inequalities relax by a lattice step. If \(v\in X_{j+1}\)
has such a neighbor outside \(X_j\), that neighbor burns by \(t_0+j\),
forcing \(v\in D_{t_0+j}\subset D_\tau\). Hence
\[
 y_{j+1}\le |Z_j|+D^*.                                                   \tag{10}
\]

First \(y_j\le y_0=o(W)\le |P_l|/2\) eventually. Every point of \(X_j\)
on its inner boundary within \(P_j\) is missing from \(Z_j\).
The cut estimate and \(j_{P_j}\ge j_{P_l}\) show that for \(y_j\ge K_0^dP\),
where \(K_0\ge1\) and \(c_dK_0\ge2C\), (2) and (10) give
\[
 y_{j+1}\le y_j-(c_d/2)j_{P_l}(y_j).
\]
The decreasing time estimate and \(r_{P_l}(y_0)=o(n)\) if \(y_0\ge1\)
give \(y_{j_1}<K_0^dP\) by \(j_1=o(n)\), taking \(j_1=0\) if already
below threshold.

Next embed **the whole box** into \(\Gamma_J\). Keep coordinates in \(J\)
and all thin coordinates unchanged. In each other macroscopic coordinate
use distance from the unique endpoint selected by the enlarged interval,
namely \(v_i\) or \(N_i-1-v_i\). For points of \(P_0\), every omitted
macroscopic face is farther than one lattice step away for large \(n\),
by the \(4\eta\) margin and endpoint convergence. A selected physical face
is exactly the end of its model ray, and both thin faces are retained.
Thus all model neighbors of images of points in \(P_0\) correspond to
actual neighbors in \(Q_n\), even at a physical face. In particular
\[
 N_{\Gamma_J}[Z_j]\subset X_j                                           \tag{11}
\]
in these coordinates, by the definition of \(Z_j\).

For \(j\ge j_1\), whenever \(|Z_j|/P\ge H_q(\beta+\delta)\), it lies in
the fixed positive range from \(H_q(\delta)\) to \(K_0^d\) (if the range
is empty the condition never holds). By (8) and (11),
\(y_j-|Z_j|\ge(\beta+\delta/2)M\) eventually, uniformly. Thus (10)
decreases \(y_j\) by at least \(\delta M/2\) on each such step. There
can be at most \(2K_0^dT/\delta=o(n)\) of them. Some \(j_1\le j<l\)
therefore has \(|Z_j|/P<H_q(\beta+\delta)\), giving
\(y_{j+1}/P\le H_q(\beta+\delta)+C/T\). The saved vertices of
\(P(\eta/2)\) belong to every \(X_j\), proving (9).
In particular a finite cover of \(Q\) by sufficiently small rectangles
with a common admissible \(\eta\) gives \(|E_n|=O(P)\) by (9), since
their open enlargements cover all scaled vertices for large \(n\).

## 6. Identifying the limiting measures

Take a compact cube \(K_*\) containing \(Q\) and all scaled vertices.
In addition to \(\nu_n=P^{-1}\sum_{v\in E_n}\delta_{v/n}\), consider
\[
 \sigma_n=M^{-1}\sum_{v\in D_{\lfloor Ln\rfloor}}
                \delta_{(t(v)/n,v/n)},
\]
where \(t(v)\) is its unique placement turn. The mass bounds just proved
and the allowance bound give joint weak subsequential compactness on
\(K_*\) and \([0,L]\times K_*\), by weak compactness of bounded positive
measures on compact metric spaces. Write \(\nu,\sigma\) for any joint
limits and \(\mu\) for the spatial marginal of \(\sigma\). The scaled
positions have uniform distance \(o(1)\) from \(Q\), so both spatial
measures are supported there. We use the portmanteau inequalities for
open and closed sets. For \(0\le r<L\) and \(0<e<L-r\),
\[
 \sigma([0,r]\times K_*)\le
 \liminf_n \sigma_n([0,r+e)\times K_*)\le F(r+e).
\]
The half-open interval here is relatively open. Letting \(e\downarrow0\)
gives the closed deadline bound \(F(r)\).

For \(K,\eta\) as in Section 5 put
\(C_{K,\eta}=[0,\rho_K+(m+3)\eta]\times\overline U(K,\eta)\),
intersected with the ambient compact domain. This is closed and
\(\beta=\sigma_n(C_{K,\eta})\). The open set on the savings side of
(9) and the closed set on its defense side give
\[
 \nu(U(K,\eta/2))
 \le \liminf_n\nu_n(U(K,\eta/2))
 \le H_q(\sigma(C_{K,\eta})+\delta)+\delta.
\]
Let \(\delta\downarrow0\). For \(K=\{x\}\) and small \(\eta\) the index
is \(q(x)\). Decreasing \(\eta\) to zero and using spatial support on
\(Q\) gives
\[
 \nu(\{x\})\le H_{q(x)}\big(\sigma([0,\rho_x]\times\{x\})\big).           \tag{12}
\]

We must also exclude diffuse savings. Let \(\mathcal A\) be the at most
countable set of atoms of the finite measure \(\mu\). Given \(\epsilon>0\)
choose \(b_0>0\) with \(\phi(b_0)\le\epsilon\) by (4). Remove open
sup-norm balls of radius \(\kappa>0\) about the finitely many atoms of
mass at least \(b_0/2\), leaving a compact subset \(Q_\kappa\) of \(Q\).
Every sufficiently small diameter Borel subset of \(Q\) meeting
\(Q_\kappa\) has mass less than \(b_0\). Otherwise choose meeting points
for sets of diameters tending to zero and pass to a limit point in
\(Q_\kappa\). Every ball about it would have mass at least \(b_0\), an
impossibility by continuity from above.

Partition each macroscopic interval into equal closed subintervals
with disjoint interiors and lengths between \(\lambda/2\) and \(\lambda\)
using \(\lceil a_i/\lambda\rceil\) pieces for small \(\lambda\).
For the resulting rectangles \(K\) meeting \(Q_\kappa\), take
\(\eta=\lambda/4\). For small enough \(\lambda\) these are admissible
and \(\overline U(K,\eta)\cap Q\) has diameter at most \(3\lambda/2\)
in sup norm, hence mass less than \(b_0\). Each point of \(Q\) lies
in at most \(3^m\) enlarged rectangles, since in each coordinate a
length \(\lambda/2\) interval meets at most three partition intervals.
Their open half-enlargements cover \(Q_\kappa\). Summing the local
limit bound and using (4) gives
\[
 \nu(Q_\kappa)\le\sum_K H_0(\mu(\overline U(K,\eta)))
                 \le 3^m\epsilon\mu(Q).
\]
Letting \(\kappa\downarrow0\) covers at least \(Q\setminus\mathcal A\),
and then \(\epsilon\downarrow0\) proves the desired exclusion.

For each positive savings atom set \(b_x=G_{q(x)}(\nu(\{x\}))\).
By (12) this cost is bounded by the placement mass at that point through
\(\rho_x\). The time-location sets for distinct atoms are disjoint,
so for every \(r\ge0\)
\[
 \sum_{\rho_x\le r} b_x\le
 \sigma([0,\min(r,R)]\times Q)\le F(\min(r,R))\le F(r).                  \tag{13}
\]
This proves necessity for any weak savings limit by further extraction.
By (4) the total mass is at most \(H_0(F(R))\), hence the same bound
holds for the limsup of normalized counts by compactness and convergence
of total masses. Equality for \(F(R)>0\) forces a single atom, with
\(q(x)=0,\ b_x=F(R)\) and \(F(\rho_x)=F(R)\) by (13).

## 7. Realizing all the profiles

Fix an escaping sequence and witness times \(u_n\). Every construction
copies its placements on turns \(0,\ldots,u_n-1\). This preserves
\(B_{u_n}\) exactly and sacrifices only \(o(M)\) available placements.
With no further placements, every joint limit has \(\sigma=0\), hence
\(\nu=0\), so compactness gives convergence to zero. This also covers
the only possible profile when \(F(R)=0\).

For a nonempty finite list of distinct \(x_i\) and positive \(b_i\),
suppose first that
\[
 \sum_{\rho_j\le \rho_i} b_j<F(\rho_i),\qquad \rho_i=\rho_{x_i}.
\]
All \(\rho_i>0\), and continuity and finiteness of the list allow one
\(e\in(0,\min_i\rho_i)\) with the same strict inequalities for
\(F(\rho_i-e)\) on the right. This requires no strict increase of \(F\).

Choose centers \(p_i\in Q_n\) by rounding down \(nx_{i,l}\) in interior
macroscopic coordinates, using the corresponding actual endpoint in the
others and zero in every thin coordinate. Thus \(p_i/n\to x_i\). Let
\(q_i=q(x_i),\ h_i=\lfloor T A^{-1}(b_i/2^{q_i})\rfloor\) and let
\(O_i,\Sigma_i\) be the closed ball and sphere of radius \(h_i\) at \(p_i\).
Eventually these balls are disjoint, since their radii are \(o(n)\)
and the finitely many centers have distinct limits. Interior coordinates
have room on both sides. The signed counts of Section 2 and (3) give
\[
 |\Sigma_i|/M\to b_i,\qquad |O_i|/P\to H_{q_i}(b_i).
\]
Every point of \(O_i\) is at distance at least \(\rho_i n-o(n)\) from
\(s\), strictly above \(\lfloor(\rho_i-e)n\rfloor\) for large \(n\).

From turn \(u_n\) use available placements successively on all remaining
sphere vertices in nondecreasing order of \(\rho_i\), breaking ties
arbitrarily and skipping already defended vertices. Stop placing when
this list ends. Indeed even the schedule of jobs computed just from
capacities completes every group with common deadline
\(\lfloor(\rho_i-e)n\rfloor\) by that turn. The cumulative available
capacity from \(u_n\) through that turn divided by \(M\) tends to
\(F(\rho_i-e)\), strictly above the limiting job count through the end
of the group divided by \(M\). All jobs are available from the start,
so unused capacity never needs to carry over. The distance bound makes
every assigned placement legal. No sphere vertex ever burns, and fire
starting outside the ball cannot reach the interior without crossing its
sphere. Thus every \(O_i\) is saved. Finitely many small \(n\) may use
just the prefix.

There are no other placements except the negligible prefix. Hence the
spatial marginal of every joint limit is \(\sum b_i\delta_{x_i}\), by
the sphere counts and shrinking scaled diameters. Section 6 supports
the savings on these same points, with mass at most \(H_{q_i}(b_i)\)
at each by (12). Conversely every fixed closed ball about \(x_i\) of
positive radius contains \(O_i/n\) eventually, so the closed-set
inequality gives mass at least \(H_{q_i}(b_i)\) there. Shrink it to
the point. Every joint limit gives exactly the proposed savings and
compactness proves full convergence.

Finally enumerate any admissible nonempty list and take the first \(j\)
entries (or all if fewer), multiplying their costs by \(j/(j+1)\).
At each retained deadline \(F(\rho_i)\ge b_i>0\), so the strict case
applies even on plateaus. The approximating measures tend to the desired
measure in total variation by continuity and summability from (4) and the
prescribed budget inequality at \(R\). For clarity, use a metric for
weak convergence on the compact cube, for instance the sum over a
countable uniformly dense family in the unit ball of continuous functions,
including \(1\), of the absolute integral differences capped at one and
weighted by \(2^{-i}\), \(i\ge1\). This metrizes weak convergence since
convergence on \(1\) bounds masses and uniform approximation then suffices.
For approximation \(j\) choose strictly increasing integers \(n_j\)
so its constructed family stays within \(1/j\) of that approximation
for all \(n\ge n_j\). Use that family on \(n_j\le n<n_{j+1}\).
The triangle inequality gives full convergence. All families have the
same prefix, so escape persists even with accumulating centers or deadlines
approaching zero. A single farthest corner with cost \(F(R)>0\) satisfies
the budget conditions and attains the bound, completing the general law.

## 8. Constant strength and advance placements

We now prove escape under the extra assumptions for constant strength.
Choose \(f\) free coordinates whose distances to both ends tend to infinity.
In every other coordinate choose the sign pointing toward a farther
endpoint. From \(s\) take the cone of integer displacements with these
prescribed signs (zero allowed) and arbitrary free coordinates. Let
\(\mathcal L_t\) be the vertices at norm \(t\) in this cone translated
by \(s\). It fits through an integer range \(l_n\to\infty\), by taking
the minimum of the allowed distances to endpoints, since \(\min_i N_i\to
\infty\). Put \(\Delta=d+f\). For \(A\subset\mathcal L_t\) write
\(\Gamma A\) for its neighbors in \(\mathcal L_{t+1}\).

For any cone fitting through \(l\), define
\[
 A_t=B_t\cap\mathcal L_t,\qquad
 Y_t=\left|D_{t-1}\cap\bigcup_{j=t+1}^l\mathcal L_j\right|,\qquad
 m_t=|A_t|-Y_t .
\]
Then \(m_0=1\), \(m_t\le |A_t|\), and for \(0\le t<l\)
\[
 m_{t+1}\ge m_t+|\Gamma A_t|-|A_t|-k.                                   \tag{14}
\]
In fact \(|A_{t+1}|\ge|\Gamma A_t|-|D_t\cap\mathcal L_{t+1}|\).
The subtracted count plus \(Y_{t+1}\) is at most \(Y_t+k\) by disjointness
of layers. This accounts for an advance defense when placed and removes
its charge from the outstanding count when its layer is reached.

### Expansion facts

Let \(S_r=\{0,e_1,\ldots,e_r\}\subset\mathbb Z^r\) and let \(\xi_r(k)\)
be the minimum excess \(|X+S_r|-k\) for \(|X|=k\ge1\).
Deleting a point \(x\) of maximum first coordinate removes at least
\(x+e_1\) from the sumset, so the minimum excess is nondecreasing.
Two distinct translates of \(S_r\) share at most one point, since its
ordered nonzero differences are all distinct. Counting one, two and
three translates, with pairwise overlaps subtracted, yields
\[
 \xi_r(1)=r,\qquad \xi_r(2)\ge 2r-1,\qquad \xi_r(3)\ge 3r-3.                   \tag{15}
\]

In dimension two let \(k_y\) be row sizes of \(X\) and let \(d_y\)
count new points of \(X+S_2\) in row \(y\). Each occupied row gains
at least one, and \(d_y\ge k_{y-1}-k_y\) for every integer \(y\).
For the \(i\)-th occupied row in increasing order,
\(k_y\le\sum_{z>y}d_z\le B-i\) by telescoping, where \(B=\sum_z d_z\).
Thus \(k\le B(B-1)/2\), with no assumption about gaps. In particular
\(\xi_2(4)\ge4,\ \xi_2(7)\ge5\).
Also \(\xi_3(5)\ge7\). With occupied horizontal slice sizes
\(k_1,\ldots,k_p\) in increasing height, the excess is at least
\(\sum_i \xi_2(k_i)+k_p\) by expanding in each plane and including the
translate above the top. This suffices if \(p\ge3\) or \(p=1\);
for \(p=2\) the splits \((1,4),(2,3),(3,2),(4,1)\) give lower bounds
\(10,9,8,7\), respectively.

For free coordinates choose arbitrarily a sign for each zero value.
Classify displacements by their free signs under this convention.
For any nonempty \(A\subset\mathcal L_t\), with nonempty class sizes \(k_i\),
\[
 |\Gamma A|-|A|\ \ge\ \sum_i \xi_{d-1}(k_i)\ \ge\ \xi_{d-1}(|A|).             \tag{16}
\]
Indeed take in each coordinate just the step increasing absolute value
in the assigned sign. The successors stay in the class, so different
classes give disjoint sets. Within a class and layer, projection to
the first \(d-1\) absolute values is injective since the last absolute
value is determined. The restricted successors project exactly to the
sum with \(S_{d-1}\). For the second inequality take minimizing sets
for each size, translated far enough apart that even their sumsets are
disjoint. Their union witnesses the claimed bound.

Two early layers give stronger estimates. If \(A\subset\mathcal L_1\)
has size at least two, each signed unit direction has at least
\(\Delta-1\) successors, excluding at most its opposite from the
\(\Delta\) steps. Two distinct directions share at most their sum.
Each additional direction adds its double, unique to it, so
\[
 |\Gamma A|-|A|\ge 2\Delta-5.                                           \tag{17}
\]
If \(d=f=3\) and \(A\subset\mathcal L_2\) has size at least five, then
\[
 |\Gamma A|-|A|\ge6.                                                     \tag{18}
\]
At radius two, the ternary sign pattern determines a point, since it
has one nonzero coordinate of magnitude two or two of magnitude one.
Choose a coordinate where two patterns differ and assign its zero sign,
if needed, to separate them. At least two classes occur. Three or more
give at least six by (16). For two classes of sizes at least two, each
gives at least three by (15). With a singleton the other has at least
four, giving at least \(2+4\).

### Starting and continuing growth

Use the worst allowed bound \(k_0=\Delta-2\) in (14).
The first layer has \(\Delta\) points, so \(m_1\ge2\). By (17)
\(m_2\ge2+(2\Delta-5)-k_0=\Delta-1\).
There is a time \(t_0\le3\) with \(m_{t_0}\ge x_0\ge2\) and
\(\xi_{d-1}(x_0)\ge\Delta-1=k_0+1\), as follows.

* If \(f\le d-2\), take \(t_0=1,\ x_0=2\) since \(2d-3\ge\Delta-1\).
* For \(f\ge d-1,\ d\ge5\), take \(t_0=2,\ x_0=3\) since
  \(3d-6\ge2d-1\). The same choice works for \(d=4,f=3\), since
  \(3d-6=6=\Delta-1\).
* For \(d=f=4\), take \(t_0=2,\ x_0=5\) by \(\xi_3(5)\ge7\).
  For \(d=3,f=2\), take \(t_0=2,\ x_0=4\) by \(\xi_2(4)\ge4\).
* For \(d=f=3\), \(m_2\ge5\), so (18) gives
  \(m_3\ge5+6-4=7\). Take \(t_0=3,\ x_0=7\) by \(\xi_2(7)\ge5\).

By (14), (16) and monotonicity of the minimum excess, \(m_t\) now
increases by at least one each step through the range of the cone.
Thus \(m_t\ge t-1\) for \(3\le t\le l_n\). The sets \(A_j,\ j\le t\),
are disjoint subsets of \(B_t\), giving
\[
 |B_t|\ge \sum_{j=3}^t(j-1)=(t^2-t-2)/2\ge t^2/4
 \qquad(4\le t\le l_n).                                                 \tag{19}
\]

The cone range could grow very slowly. To go beyond it take
\(\gamma=2(2k_0+1)/c_d\) and a fixed integer \(t_*\ge4\) so large that
\(r_*=(t_*^2/4)^{1/d}\ge\gamma^2\). Eventually \(l_n\ge t_*\),
\(\min_i N_i\ge r_*\), and \(W/N_{(1)}^2\ge\gamma^2\) by \(n^2=o(W)\).
The function
\[
 x\longmapsto\log V_n(e^x)-2x=\sum_i\min(x,\log N_i)-2x
\]
is concave, so throughout \(r_*\le r\le N_{(1)}\),
\[
 V_n(r)/r^2\ge\min(r_*^{d-2},W/N_{(1)}^2)\ge\gamma^2
\]
using \(d\ge3\). If \(t\ge t_*\) and \(t^2/4\le |B_t|\le W/2\), set
\(r=r_{Q_n}(t^2/4)\ge r_*\). Then
\(j_{Q_n}(t^2/4)=(t/2)\sqrt{V_n(r)/r^2}\ge\gamma t/2\).
By Section 3 and at most \(k_0(t+1)\) defenses, the next count is at least
\[
 t^2/4+(2k_0+1)t-k_0(t+1)\ge(t+1)^2/4.
\]
Starting from (19) and using persistence once half is reached proves
\(|B_t|\ge\min(t^2/4,W/2)\) for every \(t\ge t_*\), uniformly in strategy.

For \(M=n\), Section 1 gives \(T=o(n)\). Take
\(u_n=\lfloor(Tn^3)^{1/4}\rfloor=o(n)\). Both \(u_n^2/(Tn)\sim
\sqrt{n/T}\) and \(W/(Tn)\) diverge. Hence every strategy sequence
escapes. The normalized cumulative allowance tends to \(F(r)=kr\).
Applying Sections 6–7 to maximizing strategies and to the attaining
construction gives \(S_n/(Tn)\to H_0(kR)\) and the full profile law
whenever the side ratios converge. Maxima exist since the possible
counts form a nonempty finite set.

Without side-ratio convergence, from any subsequence extract one with
all ratios converging. There let \(r=A^{-1}(kR)>0\). For
\(0<r_-<r<r_+\), (3) gives
\(L_n(\lfloor r_-T\rfloor)<kRn<L_n(\lfloor r_+T\rfloor)\) eventually.
Monotonicity of the layers in this range proves existence of the
first crossing \(h_n\) and \(h_n/T\to r\). Thus
\(C_n(h_n)/(Tn)\to V(r)=H_0(kR)>0\). Failure of eventual existence or of
\(S_n/C_n(h_n)\to1\) would persist on some subsequence, contradicting
this extraction. On any subsequence with a convergent saving profile
for asymptotically optimal strategies, extract convergent ratios once
more. The same profile has the maximal mass for those ratios, hence by
Section 6 is supported on a single corner with \(k\rho_x=kR\).
This does not require the same corner on different subsequences.

## 9. Exact containment at the next strengths

Under the stated endpoint assumptions, eventually all sides have at
least two vertices and all \(f\) free coordinates have room for two
steps in both directions. The ignition has degree \(\Delta=d+f\).
For \(k\ge\Delta\), defending all its neighbors on turn zero achieves
the unavoidable one burn.

For \(f\ge1,\ k=\Delta-1\), at least one neighbor must also burn.
Leave just \(u=s+e_i\) exposed for a free coordinate \(i\). Its degree
is still \(\Delta\), and its neighbors other than \(s\) are at distance
two from \(s\), hence unburnt and previously undefended on turn one.
Defend them all then. This contains the fire at exactly two burns.

If \(f=0,\ k=d-1\), let \(l=\min_i(N_i-1)\) and orient every coordinate
inward from the corner. The cone fits to layer \(l\), and (16) gives
excess at least \(d-1\) for every nonempty layer subset. By (14)
\(m_t\ge1\) through layer \(l\) by induction from \(m_0=1\).
At least \(l+1\) vertices burn. Conversely choose a shortest side and
let \(v_0=s,v_1,\ldots,v_l\) run straight across it. On turn \(t\)
for \(0\le t\le l\) defend the \(d-1\) neighbors of \(v_t\)
off this line. These are distinct at different turns, and by induction
only \(v_0,\ldots,v_t\) are burning then. All earlier lateral neighbors
are blocked, leaving just \(v_{t+1}\) to ignite if \(t<l\), and none
at the last step. Subtracting the resulting \(l+1\) burns from \(W\)
gives the claimed exact formula.

## 10. The slab at all thicknesses

Here \(W=n^2w,\ w=w_n\to\infty,\ w=o(n)\), so the constant-strength
result with \(f=0,\ k=1\) applies. Put \(b=R>0,\ c_n=w/\sqrt n\).
For \(0\le h<n\) the number with third coordinate \(j\) in the layer
is \(h-j+1\) for \(0\le j\le\min(h,w-1)\), and the count through that
layer with the same \(j\) is \(\binom{h-j+2}{2}\). Summing gives
\[
 L_n(h)=\binom{h+2}{2}-\binom{h-w+2}{2},\qquad
 C_n(h)=\binom{h+3}{3}-\binom{h-w+3}{3},                                \tag{20}
\]
where a top index below the bottom gives zero. In particular for
\(h\ge w-1\) in this range, \(L_n(h)=w(h+1)-w(w-1)/2\).

Take any subsequence and pass to \(c_n\to c\in[0,\infty]\).
For \(0<c<\infty\) and \(h/\sqrt n\to r\ge0\), (20) gives
\[
 L_n(h)/n\to [r^2-(r-c)_+^2]/2,\qquad
 C_n(h)/n^{3/2}\to [r^3-(r-c)_+^3]/6
\]
with \(u_+=\max(u,0)\). The first function increases strictly from
zero to infinity, so by bracketing with fixed scaled radii on both sides
of the solution, \(h_n/\sqrt n\) tends to the radius where it equals
\(b\). This is \(\sqrt{2b}\) when \(c\ge\sqrt{2b}\), giving volume
\((2b)^{3/2}/6\). Otherwise it is \(b/c+c/2\), giving volume
\[
 \big((b/c+c/2)^3-(b/c-c/2)^3\big)/6=b^2/(2c)+c^3/24.
\]
The expressions agree at \(\sqrt{2b}\), giving continuity there.
For \(c=\infty\), at every bounded scaled radius the subtracted terms
eventually vanish. The same bracketing gives radius limit \(\sqrt{2b}\)
and volume limit \((\sqrt2/3)b^{3/2}\), equal to the eventual
\(\Lambda_b(c_n)\).

For \(c=0\), take \(h=\lfloor rn/w\rfloor\) for any fixed \(r>0\).
Then \(w=o(h)\) and \(h=o(n)\), so the linear layer formula gives
\(L_n(h)/n\to r\). Bracketing \(b\) now gives \(h_n\sim bn/w\).
Uniformly in \(0\le j<w\), \(\binom{h_n-j+2}{2}\sim h_n^2/2\), whence
\[
 C_n(h_n)\sim wh_n^2/2\sim b^2n^2/(2w)
 \sim n^{3/2}\Lambda_b(c_n)
\]
since \(w^3/24=o(n^2/w)\). All bracketing tests lie below \(n\) and the
layers are nondecreasing there. In every case the ratio to the specified
expression tends to one. The subsequence criterion and Section 8 therefore
give \(S_n\sim n^{3/2}\Lambda_b(c_n)\) even for oscillating thicknesses.

## 11. Reproducible finite checks

The proof above uses no computational inference. The following independent
finite tests are implemented in `verify.py`. They check local estimates,
thresholds and counting formulas only.

* In \(\mathbb Z\times\mathbb N_0\) the test takes all 32,767 nonempty
  subsets of \([-2,2]\times[0,2]\) on the lattice. In \(\mathbb Z^2\)
  it takes all 511 nonempty subsets of \([-1,1]^2\). Neighbors are
  counted in the entire respective graph. For each compression it checks
  preservation of size and nonincrease of boundary, then simultaneous
  compression, the deviations in (7) from half or a quarter, and the sum
  of one-sided minima for the actual folded parts. The sum equals the
  original boundary for 157 and 57 sets respectively.
  The minima in \(\mathbb N_0^2\) are computed by enumerating integer
  partitions of each size. Indeed replacing each ray fiber by an initial
  interval gives the same nesting proof as in Section 4 with one added
  neighbor instead of two for a nonempty fiber. Compressing both axes
  leaves a down-set whose nonincreasing row lengths are a partition,
  and every partition gives such a set.
* Of the 18 points of the radius-two sphere in \(\mathbb Z^3\), all
  258,096 subsets of size at least five are tested against the radius-three
  sphere. The minimum excess is eight, sufficient for (18).
* To test minimum burns, enumerate connected sets containing the ignition
  in order of size, adjoining one neighbor at a time. This enumerates all
  candidates since a rooted spanning tree permits that ordering. If exactly
  a given set burns, no point in it is defended and its fire times are the
  distances within its induced graph. Every exterior neighbor must be
  defended by the turn of its earliest neighboring burn. Thus the number
  due through each turn \(t\) must be at most \(k(t+1)\), and this suffices
  by placing in increasing deadline order from turn zero. Indeed, inductively
  no exterior point can ignite, and the intrinsic balls burn on schedule.
  The exhaustive minima for \(3\times4\times5\) from zero at strengths
  \(2,3\) are respectively \(3,1\), and for \(7\times3\times3\) from
  \((3,0,0)\) at strengths \(3,4\) they are \(2,1\).
* In \(60\times6\times6\) from zero, defend \((40,y,z)\) on turn
  \(15+\lfloor15(6y+z)/36\rfloor\) for \(0\le y,z<6\).
  The replay checks legality of all 36 placements and stabilization.
  Exactly the 720 vertices with first coordinate at least 40 survive,
  including the wall. This is a finite illustration with varying allowances.

For the slab test the threshold is \(2n\) from the limiting corner distance
\(b=2\). The table uses \(v=C_n(h_n)/n^{3/2}\), \(u=\Lambda_2(w/\sqrt n)\)
and signed relative error \(100(v/u-1)\) in percent. The script accumulates
layers through the first crossing and independently sums the triangular
slice sizes. The two square values of \(n\) allow exact rational comparisons.

| \(n\) | \(w\) | \(h_n\) | \(v\) | \(u\) | error (%) |
|---:|---:|---:|---:|---:|---:|
| 10000 | 10 | 2004 | 20.020045000 | 20.000041667 | +0.100016458 |
| 10000 | 199 | 199 | 1.353399000 | 1.333383417 | +1.501112317 |
| 10000 | 200 | 199 | 1.353400000 | 1.333333333 | +1.505000000 |
| 10000 | 201 | 199 | 1.353400000 | 1.333333333 | +1.505000000 |
| 10000 | 1000 | 199 | 1.353400000 | 1.333333333 | +1.505000000 |
| 1000000 | 31 | 64531 | 64.518872233 | 64.516130274 | +0.004250037 |
| 1000000 | 1999 | 1999 | 1.335333999 | 1.333333833 | +0.150012362 |
| 1000000 | 2000 | 1999 | 1.335334000 | 1.333333333 | +0.150050000 |
| 1000000 | 2001 | 1999 | 1.335334000 | 1.333333333 | +0.150050000 |
| 1000000 | 31622 | 1999 | 1.335334000 | 1.333333333 | +0.150050000 |
