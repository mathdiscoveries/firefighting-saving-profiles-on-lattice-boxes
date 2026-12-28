# Saving profiles for unrestricted firefighting on boxes

For positive integers N, P_N is the path on 0,…,N−1. A box is a Cartesian product of paths with edges between vertices differing by one in a single coordinate and equal elsewhere. Write ||x||₁=Σ_i|x_i| for Manhattan distance from zero and |X| for the size of a finite set X. In the box Q_n only s_n burns initially. For integer t≥0, B_t is the burning set after t spreads. On turn t, after these spreads and before the next, at most g_n(t) previously undefended, unburnt vertices anywhere in the box may be permanently defended. Unused capacity expires. Fire then spreads simultaneously from all burning vertices to every undefended neighbor and persists. A strategy is a sequence of legal placements. With k firefighters, g_n(t)=k on every turn. E_n consists of all vertices that never burn, including defenses. S_n is the maximum of |E_n| over strategies. Asymptotic optimality means |E_n|/S_n→1.

All limits are as the positive integer n tends to infinity. The dimension d and coordinate counts m,f,q are integers. Side limits a_i are finite, M_n is a positive real budget scale, and u,r,b are nonnegative reals. The macroscopic coordinates are those with a_i>0. A corner of the limiting box Q has each such coordinate equal to 0 or a_i and all others zero. A farthest corner is at distance R from z. In Q_n the endpoints in coordinate i are 0 and N_{i,n}−1. The slab thickness w_n is a positive integer and the argument c of Λ_b is positive. The notation vol_D denotes D-dimensional Lebesgue volume, V′ at zero is a right derivative and A^(−1) denotes the inverse function. A unit point mass at x is δ_x. A saving profile is a weak limit of the normalized counting measures of saved vertices, whose total masses are |E_n|/(T_nM_n). Weak convergence means convergence against every bounded continuous real function on ℝ^d.

Let d≥2 be fixed. For every n let Q_n=∏_{i=1}^d{0,...,N_{i,n}−1}, where the
N_{i,n} are positive integers and N_{i,n}/n→a_i. After a fixed permutation of
the coordinates, suppose a_1,...,a_m>0 and a_{m+1}=...=a_d=0 for some 1≤m≤d.
Let s_n∈Q_n satisfy s_n/n→z, let Q=∏_{i=1}^d[0,a_i], and put
R=max_{x∈Q}||x−z||₁. Consider unrestricted firefighting with arbitrary
nonnegative integer allowances g_n(t). Suppose M_n→∞, nM_n=o(|Q_n|), and
M_n^(−1)Σ_{t=0}^{⌊un⌋}g_n(t)→F(u) for every u≥0, where F is finite,
continuous, nondecreasing and F(0)=0.

Define V_n(t)=∏_{i=1}^d min(t,N_{i,n}) for real t≥1. Let T_n be the smallest
solution of V_n(T_n)/T_n=M_n, which exists for all sufficiently large n.
Suppose N_{i,n}/T_n→α_i∈[0,∞] for every i; this additional convergence can
always be obtained by passage to a subsequence. Put I={i:α_i>0}, D=|I|, and
define

V(r)=vol_D{y∈[0,∞)^I: y_i≤α_i for i∈I, Σ_{i∈I}y_i≤r}/∏_{i∈I}min(1,α_i),
A(r)=V′(r),

where an infinite upper bound imposes no constraint. Then at least two α_i are
infinite, and A is a continuous strictly increasing bijection of [0,∞) onto
itself. For 0≤q≤m and b≥0 define H_q(b)=2^q V(A^(−1)(b/2^q)). For x∈Q put
q(x)=|{i≤m:0<x_i<a_i}|.

Call a sequence of strategies escaping if |B_{u_n}|/(T_nM_n)→∞ for some
nonnegative integers u_n=o(n). Suppose at least one escaping sequence exists.
The complete set of weak subsequential limits over escaping sequences of the
measures (T_nM_n)^(−1)Σ_{v∈E_n}δ_{v/n} is exactly the zero measure and the
measures

Σ_i H_{q(x_i)}(b_i)δ_{x_i},

where the index set is finite or countably infinite, the x_i are distinct
points of Q, the b_i are positive real numbers, and Σ_{i:||x_i−z||₁≤r}b_i≤F(r)
for every r≥0. Every listed measure is realizable along the full sequence. In
particular, the sharp upper bound on the limiting normalized number saved is
H_0(F(R)), and it is attained. If F(R)>0, every maximizing limiting measure is
supported on one corner x of Q with F(||x−z||₁)=F(R).

For the following constant-strength assertion suppose additionally d≥3, min_i
N_{i,n}→∞ and n²=o(|Q_n|). Let f∈{0,...,d} be such that at least f coordinates
satisfy min(s_{n,i},N_{i,n}−1−s_{n,i})→∞. For every fixed integer 1≤k≤d+f−2,
every strategy sequence with k firefighters per turn is escaping for M_n=n.
Consequently the unrestricted maximum satisfies S_n=(H_0(kR)+o(1))T_n n, and
the full profile assertion holds with F(r)=kr. Equivalently, without requiring
convergence of the α_i, let h_n be the smallest nonnegative integer h for
which |{v∈Q_n:Σ_i v_i=h}|≥kRn. Then S_n=(1+o(1))|{v∈Q_n:Σ_i v_i≤h_n}|. Every
asymptotically optimal sequence concentrates its normalized savings at a
single farthest macroscopic corner along each convergent profile subsequence.

If exactly f coordinates have distances to both endpoints tending to infinity
and every other coordinate of s_n is an endpoint, the next strength has the
following exact behavior for all sufficiently large n. For f≥1 and k=d+f−1,
S_n=|Q_n|−2. For f=0 and k=d−1, S_n=|Q_n|−1−min_i(N_{i,n}−1). For k≥d+f,
S_n=|Q_n|−1.

In particular, for Q_n=P_n×P_n×P_{w_n}, where w_n→∞ and w_n=o(n), with one
firefighter and any ignition satisfying s_n/n→z, put c_n=w_n/√n and b=R. Then
S_n=(1+o(1))n^(3/2)Λ_b(c_n), where Λ_b(c)=b²/(2c)+c³/24 for 0<c≤√(2b), and
Λ_b(c)=(√2/3)b^(3/2) for c≥√(2b). Thus the precise crossover from
S_n∼b²n²/(2w_n) to the three-dimensional corner law occurs on the thickness
scale √n, with an explicit non-power-law transition function.
