# Orbit estimates for the subgroup count

These notes develop bounds for $S_n$-conjugacy classes of subgroups,
using the four critical permutation actions and odd markers in Sarid's
manuscript. A class contributes its number of conjugates to the labelled
count. The Lean proof of the relative limit for labelled subgroups uses
Sarid's orbit-deletion method and boundedness induction. The labelled
counting recurrence and related fibre comparisons bound the remainder.
[Sarid, Section 2 and Table 1](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/critical.tex) ·
[Checked labelled counting recurrence](subgroup_count_and_order.md#the-checked-counting-recurrence)

Write $R=\lfloor n/2\rfloor$ and $\varepsilon=n-2R$. The class benchmark is
$$
 p_j=[y^j]\exp(y+7y^2/6+y^4/12),\qquad
 c_n^*=p_R+\varepsilon p_{R-1},\qquad B_n=G_R(1)c_n^*,
$$
where $p_{-1}=0$ and $G_R(1)$ is the number of subspaces of
$\mathbb F_2^R$.

## Sources for the written comparisons

- The small-support argument uses Kovács and Praeger's $p$-quotient bound
  and equality cases. Their corollary gives the $3^{b/3}$ bound on the
  full abelianization. [Theorem and corollary, pp. 283–284](https://msp.org/pjm/1989/136-2/pjm-v136-n2-p05-s.pdf#page=2)
- The character comparisons bound the number of irreducible complex
  characters of an exterior permutation group through the number of its
  element conjugacy classes. [Garonzi and Maróti, Theorem 1.1](https://arxiv.org/pdf/1407.5827#page=1)
- The small-support and hot moment estimates use the quantitative ordinary
  count $\log_2 N_b\le b^2/16+O(b^{3/2})$. [Roney-Dougal and Tracey, Theorem 1](https://arxiv.org/html/2503.05416v1#S1)
- The large-width envelope uses transitive and induced-module generator
  bounds, a primitive composition-length bound, and a bound on the number
  of conjugacy classes of generated transitive permutation groups.
  [Tracey, Theorems 1.1 and 1.6 and Corollary 4.27](https://pure-oai.bham.ac.uk/ws/files/147250737/transgens1.pdf) ·
  [Glasby, Praeger, Rosa and Verret, Theorem 1.3](https://arxiv.org/pdf/1712.05520#page=2) ·
  [Jaikin-Zapirain and Pyber, Theorem 3.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf)
- The nonaffine comparisons use the least proper index and outer
  automorphism bounds for nonabelian simple groups and the primitive
  action tables in small degrees.
  [Ballester-Bolinches, Esteban-Romero and Jiménez-Seral, Theorem A(4)](https://arxiv.org/pdf/2203.16976v2#page=4) ·
  [Dixon and Mortimer, Appendix B, Tables B.2 and B.4](https://doi.org/10.1007/978-1-4612-0731-3)
- Two bounded-action comparisons are adapted from Sarid's central-$C_4$
  section and natural $S_4$ fibre bound. The companion affine notes use
  the Feit–Thompson odd-order theorem in the sixteen-point comparison.
  [Sarid, Section 17.4](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/exceptional_pair_lifts.tex#L1002) ·
  [Sarid, Lemma 14.1](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/primitive_consumers.tex) ·
  [Sixteen-point comparison](affine_orbits.md#sixteen-point-affine-blocks)

## Critical profiles and effective normalizers

The critical permutation actions are $C_2,V_4,D_8,E_8$ in degrees $2,4,4,8$. In
odd degree add either a fixed point or a natural $S_3$ orbit. Retain every lift
with full projection onto each displayed action.
[Sarid, Section 2 and Table 1](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/critical.tex)

Write $(a,v,b,e)$ for the even multiplicities and $s\in\{0,\ldots,\varepsilon\}$ for the $S_3$ marker. The binary quotient rank is $R=a+2v+2b+4e+s$. The effective normalizer on the binary quotient has size
$$
J(a,v,b,e)=a!6^v v!\,b!\,12^e e!.
$$
The $C_2,D_8,S_3$ normalizers act trivially on their binary quotients. The normalizer of the regular $V_4$ is $S_4$, whose induced action is $\mathrm{GL}_2(\mathbb F_2)$. The normalizer of $E_8$ is the full $C_2\wr S_4$ on the four pairs. Its kernel on the quotient over the central flip is exactly $E_8$. Indeed its pair permutation must act trivially on the translation group of the pair indices, hence is a translation. After removing it, an odd flip pattern changes a translation by a nonconstant even pattern. To see this, subtract an even flip pattern, which acts trivially, and check a single flip: its difference with any nontrivial translate is exactly two flips. This is nonzero modulo the constant pattern. The kernel has size $32$, so the effective group has order $12$. The extra factorials come from permuting equal action blocks. A subgroup projecting to each action has those actual orbits and actions, so conjugacy at fixed profile is precisely the product normalizer orbit relation.

## Invariant binary subspaces

For $A\in\mathrm{GL}_R(\mathbb F_2)$ with $\rho=\operatorname{rank}(A-I)>0$,
the fraction of subspaces invariant under $A$ is at most
$2^{-\rho R/8+O((\rho+1)\log R)}$ with an absolute constant.

View the space as an $\mathbb F_2[t]$ -module, with $t$ acting by $A$. For
each irreducible factor $f$, let $a_{f,j}$ count the $f$ -primary cyclic
summands of length at least $j$. Write $d_f=\deg f$. Then
$\sum_{f,j}d_f a_{f,j}=R$ and $a_{t-1,1}=R-\rho$. Every $a_{f,j}$ is at most
$\max(R-\rho,R/2)$, since for $f\ne t-1$ one has $d_f\ge2$.

For a prospective submodule type with analogous column lengths $b_{f,j}$, the
number of submodules of that type is at most the number of homomorphisms from
that module divided by the order of its automorphism group. The homomorphism
group has order $2^{\sum_{f,j} d_f a_{f,j}b_{f,j}}$, since the dimension of
maps between two cyclic primary blocks equals $d_f$ times the smaller of their
lengths. Its endomorphism group as an additive group has order
$2^{\sum_{f,j}d_f b_{f,j}^2}$. In each primary summand, reduction modulo $f$
gives triangular block maps when the cyclic blocks are sorted by length. The
diagonal blocks for the separate lengths are arbitrary and uniform. An
endomorphism is invertible precisely when these diagonal blocks are invertible.
The forward implication is immediate. For the converse, surjectivity modulo $f$
gives surjectivity on the entire primary module by unraveling successively
modulo powers of $f$. Each diagonal block is invertible with probability at
least $\prod_{i\ge1}(1-2^{-i})>0$.

There are at most $\rho+1$ nonzero columns of the ambient module, since all but $(t-1,1)$ have combined weighted size $\rho$. Possible submodule types use at most those slots and number at most $(R+1)^{\rho+1}$. Hence, for a constant $C$, the total invariant-space count is at most
$$
(C(R+1))^{\rho+1}
 2^{\sum_{f,j}d_f a_{f,j}^2/4}
\le
(C(R+1))^{\rho+1}
 2^{R\max(R-\rho,R/2)/4}.
$$
Divide by $G_R(1)\asymp2^{R^2/4}$, the number of all binary subspaces. This proves the asserted probability bound. Compare the exact enumerative formula of [Fripertinger, Theorem 2](https://imsc.uni-graz.at/fripertinger/papers/ALCOMA-29.pdf).

A block-monomial effective normalizer element of rank $\rho$ moves or acts
nontrivially on at most $2\rho$ blocks. On a moved cycle of length $\ell$, the
fixed subspace is determined by one block, so its rank defect is at least
$\ell-1\ge\ell/2$. A nontrivial singleton contributes defect at least one.
There are at most $(2\rho+1)(12R)^{2\rho}$ such elements. Therefore the
nonidentity terms in Burnside for subspaces sum to $G_R(1)O(2^{-cR})$,
uniformly in the profile, for some fixed $c>0$. The same holds with subspaces
restricted to full projections and to any dimension event. The number of
subspaces lacking a full projection is $O(RG_{R-1}(1))$, by the union bound
over the at most 15 hyperplanes of each factor. Thus the canonical conjugacy
class count, including any dimension event, equals its unweighted subspace
count divided by $J(a,v,b,e)$, up to an absolute error
$O(2^{-cR}G_R(1)/J(a,v,b,e))$.

## All lifts

Let $c=b+e$ be the dimension of the central binary kernel $K_0$, and put
$d=R/2-c=a/2+v+e+s/2$. Quotient first by the forced $A_3$ on the odd orbit
when $s=1$. It is forced because a suitable power of an element projecting to
a three-cycle removes every two-group coordinate. The marker contributes a
single binary coordinate with zero binary kernel.

Write $V$ for the full binary quotient with coordinate spaces $V_i$. For a
full-projecting $k$-dimensional $U\le V$, let $L_\ell(U)$ count its lifts whose
central intersection $C\le K_0$ has codimension $\ell$. Set $L_\ell(U)=0$ for
all other subspaces. In the quotient by $C$, a lift is a complement to $K_0/C$
over $U$. If such a complement exists, the preimage of $U$ is the direct product
of two elementary abelian groups. Conversely, if all its elements square to the
identity, the preimage is an elementary abelian group of rank $k+\ell$ and has
exactly $2^{k\ell}$ complements. Summing over $C$ gives
$L_\ell(U)\ll 2^{(3R/2)\ell}$.

Let $q_i$ be the squaring form on the quotient of each $D_8$ or
$E_8$ coordinate, with values in $\mathbb F_2$. Its polar form is
nondegenerate since its radical consists of elements whose lifts
are central. The remaining coordinates have trivial squares.
Identify $C^\perp\le K_0^*$ with a space of coefficient vectors on
the $q_i$. Given an ordered basis map $\mathbb F_2^k\to U$, let
$f_i$ be its projection to $V_i$. To have a complement, the forms
$\sum_i\lambda_i q_i\circ f_i$ must vanish for all $\lambda\in C^\perp$.

Choose a reduced echelon basis of $C^\perp$. Once the coordinate
maps outside its $\ell$ pivots are chosen, each pivot map has a
prescribed pullback of $q_i$. Each such map is surjective. Its kernel
is the radical of the polar form of that pullback, so two maps
with the same pullback have the same kernel and differ by an
isometry of $V_i$. Each pivot dimension is two or four. There are
therefore at most $C_0=|\mathrm{GL}_4(\mathbb F_2)|$ choices for
a pivot map, and the pivots have combined dimension at least
$2\ell$. Allowing every linear map on the remaining coordinates
bounds the number of ordered basis maps by $C_0^\ell2^{k(R-2\ell)}$.

Divide by $|\mathrm{GL}_k(\mathbb F_2)|\asymp 2^{k^2}$. Each
$C^\perp$ allows at most $O(1)C_0^\ell 2^{-2k\ell}$ times the
total number of $k$-dimensional subspaces. There are at most
$O(1)2^{\ell(c-\ell)}$ annihilators, and each admits at most
$2^{k\ell}$ complements per $U$. Thus
$$
\sum_{\dim U=k}L_\ell(U)\ll {R\brack k}_2\,2^{-\ell(k-c+\ell)+O(\ell)}.
$$
Completing the square in $k-R/2$ yields
$$
\sum_U L_\ell(U)\ll G_R(1)\,2^{-d\ell-3\ell^2/4+O(\ell)}.
$$

An actual normalizer map can fix a lift above $U$ only if its effective action fixes $U$. Average the fixed-lift count over the actual representatives of each
effective map before summing those averages. At rank $\rho\ge64\ell$, the fraction of fixed subspaces is at most $2^{-\rho R/16}$ for large $R$. The pointwise bound on $L_\ell$, the rank multiplicity $(2\rho+1)(12R)^{2\rho}$, and the sum over ranks and $\ell\ge1$ therefore cost $G_R(1)O(2^{-c'R})$ in Burnside's numerator for an absolute $c'>0$. At ranks below $64\ell$ the number of effective maps is at most $R^{O(\ell)}$. Multiply by the averaged bound. The ratio of the noncanonical class upper bound to $G_R(1)/J$ is consequently at most
$$
O(2^{-c'R})+
O\left(\sum_{\ell\ge1}2^{-d\ell-3\ell^2/4+O(\ell\log R)}\right).
$$
For $d\ge R/100$ the ratio is exponentially small. For $d<R/100$ it is at most $2^{O((\log R)^2)}$. But then $b\ge R/2-2d>.48R$, so the sum of $1/J$ over these profiles is at most $(R+1)^5/\lfloor .48R\rfloor!$. The sum over all profiles is at least $1/(12^{\lfloor R/4\rfloor}\lfloor R/4\rfloor!\,3!)$, by taking extraspecial factors and filling with $C_2$ factors and a fixed point if needed. Their ratio is at most $2^{-(.23+o(1))R\log_2 R}$ by Stirling's formula. This absorbs the $2^{O((\log R)^2)}$ cost. These profiles have negligible class mass.

## Small noncritical support

Consider even $n=m+b$ with positive even $b$, with each critical orbit of the
subgroup lying in the $m$-point part and every orbit in the $b$-point part
noncritical. Fix $0<\zeta<2$ and restrict to $b\le(2-\zeta)\sqrt m$. The
number of these classes is exponentially small relative to the critical class
benchmark, after summing over $b$ in this range.

Put $r=m/2$ and $R=n/2$. Fix the critical profile and a conjugacy
representative $T$ of the exterior on $b$ points. Bound class fibres
under the critical normalizer, omitting the exterior normalizer for
an upper bound. Write $c$ for the rank of the binary central kernel,
$\delta_0=r/2-c$, $A_2(T)=T/(T'T^2)$ and $d=\dim A_2(T)$.

Kovács and Praeger's abelian quotient bound gives $d\le b/2$.
Equality forces a Sylow $2$-subgroup to move all $b$ points
and attains their largest abelian $2$-quotient bound. Their
equality list then leaves just the four critical actions.
The odd affine actions have a Sylow $2$-fixed point, and
regular $C_4$ has elementary quotient rank one. Their
order-32 action on $D_8$ by left and right translations
is the critical $E_8$ action. The translations on the
four central pairs induce the regular $V_4$ action there
and are even permutations on the eight points, giving the
same order-32 group of even pair flips and translations.
A noncritical exterior therefore has $d\le b/2-1$.
[Kovács and Praeger, main theorem and (11)](https://msp.org/pjm/1989/136-2/pjm-v136-n2-p05-s.pdf)

### The exterior fibre

In the binary quotient of the critical product the image
$Y\le\mathbb F_2^r\times T$ is determined by its vertical
subspace $U=Y\cap\mathbb F_2^r$ and a graph map
$T\to\mathbb F_2^r/U$. Write $u=\dim U$, $j=r-u$. A linear lift
of the graph map through $A_2(T)$ and a basis of $U$ give a
map $p:\mathbb F_2^u\oplus A_2(T)\to\mathbb F_2^r$. Each $Y$
has $|\mathrm{GL}_u(\mathbb F_2)|2^{ud}$ representations in
this way. The map induces $Y\simeq\mathbb F_2^u\times T$.

Let $L$ be the full annihilator of the lift's exact central intersection, with
$\dim L=\ell$. After quotienting out the intersection, a lift is a splitting
over $Y$. For any $\lambda\in L$, the scalar extension must also split. Its
square form vanishes on the vertical factor, and its polar form vanishes on
pairs with one vertical and one exterior argument. Thus its square function
pulled back along $p$ is determined by its exterior restriction. That
restriction comes from a cohomology class in $H^2(A_2(T),\mathbb F_2)$ whose
inflation to $T$ vanishes. On an elementary abelian group the diagonal
evaluation of a normalized $2$-cocycle is unchanged by adding a coboundary. If
$\tau$ is the dimension of this inflation kernel, there are at most $2^\tau$
such square functions. The five-term exact sequence gives
$\tau\le\dim H^1(T'T^2,\mathbb F_2)\le b/2$, using the abelian quotient bound on
the subgroup $T'T^2$.

Choose $\ell$ pivot coordinates of $L$ as in the critical lift
calculation, and specify the allowed pullback for each pivot
equation. Each fixed choice of nonpivot maps and prescribed
pullback leaves at most $C_0^\ell$ pivot maps, where $C_0$
is the same absolute constant as above. For fixed $L,u$ this
bounds the basis and graph records by
$C_0^\ell2^{\tau\ell+(r-2\ell)(u+d)}$. Divide by the number of
representations of $Y$. If a splitting exists, all splittings
differ by a homomorphism $Y\to K_0/L^\perp$, giving exactly
$2^{(u+d)\ell}$ possibilities. Thus the sum over $L$ at fixed
$j,\ell$ is bounded by
$$
 O(1)C_0^\ell \left[{c\atop\ell}\right]_2
   2^{\tau\ell+(j-\ell)(r-j+d)}.
$$
This is the literal terminal fibre estimate needed below.

### Passage to class fibres

On the quotient by the critical central kernel, each subgroup image $Y$ is determined by $U=Y\cap\mathbb F_2^r$ and a graph homomorphism $T\to\mathbb F_2^r/U$. Given $U$ there are at most $2^{dr}$ graph choices. Given a graph, if the subgroup meets the critical central kernel in codimension $\ell$, there are at most ${c\brack\ell}_2$ choices of this intersection and at most $2^{(\dim U+d)\ell}$ lifts for each. The fibre above any particular $U$ has at most
$$
O\left(2^{dr+(3r/2+d)\ell}\right)
$$
records of that codimension. A normalizer fixing any such record fixes $U$.

In Burnside, split at effective rank $\rho=128(d+\ell+1)$. Above this rank, the pointwise fibre bound times $2^{-r\rho/16}$ is at most $O(2^{-r\rho/32})$, since $d=o(r)$ in the stated range. The rank multiplicities and summation over $\ell$ give $O(G_r(1)2^{-c_1r})$ for the large-rank part of the numerator, for some absolute $c_1>0$. For ranks below this threshold the number of effective maps is $r^{O(d+\ell+1)}$. Multiply this cost by the terminal estimate at fixed $\ell$ and sum over $j$ by completing the square. The small-rank part is at most
$$
r^{O(d+1)}X_r(d)
\left(1+\sum_{\ell\ge1}
 2^{-\ell(\delta_0+d/2-\tau-O(\log(r+2)))-3\ell^2/4}\right).
$$
Here $X_r(d)$ is the count of subspaces transverse to a fixed $d$-space in dimension $r+d$. The $O(\log(r+2))$ includes the rank multiplicity and the constant $\log 72$. For large $n$, $d<r$, so the Gaussian maximum for $X_r(d)$ lies in the summation range. Each effective map has equally many representatives in the actual normalizer, so the displayed upper bounds, divided by $J$, bound the number of classes at this fixed profile and exterior.

If $\delta_0\ge b+K\log(r+2)$ for a sufficiently large absolute $K$, the parenthesis is $O(1)$. The bound $X_r(d)\le G_{r+d}(1)\le G_{R-1}(1)$ also dominates $G_r(1)$. Sum $1/J$ over critical profiles, giving the even class coefficient $c_{2r}^*$. The recurrence from differentiating $\exp(y+7y^2/6+y^4/12)$ gives $c_{2r}^*/c_{2R}^*\le R^{b/2}$ by iterating $h c_{2h}^*\ge c_{2(h-1)}^*$. There are at most $2^{b^2/16+O(b^{3/2})}$ choices of exterior class by the all-subgroup upper bound in degree $b$. The logarithm of this sector's relative class count is therefore at most
$$
-R/2+b^2/16+O(b^{3/2}+(b+1)\log n)
\le -\zeta(4-\zeta)m/16+o_\zeta(m).
$$
This gives the claimed exponential saving.

If $\delta_0<b+K\log(r+2)=O(\sqrt n)$, completing the $\ell$ -square bounds
the extra parenthesis by $2^{O(n)}$. On these profiles the number of $D_8$
coordinates is at least $r/2-2\delta_0$, so the sum of $1/J$ is at most
$(r+1)^4/\lfloor r/2-O(\sqrt n)\rfloor!$. Relative to the critical benchmark
coefficient $c_{2R}^*$ this is $2^{-(1/4+o(1))r\log_2 r}$, by the same
extraspecial-factor lower bound as above and $R-r=O(\sqrt n)$. This outweighs
the whole $2^{O(n)}$ cost. The polynomial sum over support sizes does not
affect exponential decay.
[Roney-Dougal and Tracey, Theorem 1](https://arxiv.org/html/2503.05416v1#S1)

## Orbit deletion for conjugacy classes

Write $A_n^*$ for the total number of subgroup conjugacy classes in $S_n$,
divided by $B_n$. Let $M_n$ be the labelled benchmark of the
[main blueprint](subgroup_count_and_order.md), which is Sarid's $L_n$.
Each labelled orbit coefficient is at most the corresponding class
coefficient, so $M_n/B_n\le n!$.

Differentiation gives $j p_j\ge p_{j-1}$. Hence for $n=b+w$, $w\ge1$, $r=\lfloor b/2\rfloor$, $R=\lfloor n/2\rfloor$,
$$
\frac{c_b^*}{c_n^*}\le (1+r) \max(1,R)^{R-r}
$$
with the first factor unnecessary when $b$ is even. Gaussian comparison therefore gives
$$
\log_2(B_b/B_n)
\le -\frac{(w-(w\bmod2))b}{8}-\frac{w^2}{16}
       +O(w\log(n+2)).
\tag{1}
$$
For the labelled benchmark $\widetilde M_n=M_n/n!$, write
$q_j=[y^j]\exp(y/2+y^2/6+y^4/384)$, with $q_{-1}=0$. Here
$c_n=q_R+\varepsilon q_{R-1}/6$, and differentiation gives
$j q_j\ge q_{j-1}/2$. Together with
$G_r(1)/G_R(1)\asymp 2^{\lfloor r^2/4\rfloor-\lfloor R^2/4\rfloor}$,
this gives the same leading bound for
$\log_2(\widetilde M_b/\widetilde M_n)$.
[Sarid, equation (1.2)](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf#page=3) ·
[Sarid, equation (1.3)](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf#page=4)

### Physical orbit deletion

Fix an original transitive action $U$ on $w$ deleted points up to conjugacy,
and fix a representative $J$ of the complete exterior group on $b=n-w$ points
up to conjugacy. Every corresponding source conjugacy class has a
representative in this fixed product $U\times J$. By Goursat's lemma the fibre
size is at most the sum over literal normal subgroups $N\trianglelefteq U$ of
the number of admissible epimorphisms $J\to U/N$. Source restrictions may be
retained as in Sarid's orbit envelopes. A menu with an additional certificate
index contributes the same positive sum over those indices.

A uniform cold fibre bound gives a row to the complete exterior
class count in degree $b$, weighted by $B_b/B_n$. The hot part
may be counted over all labelled exteriors, since each hot class
has at least one corresponding labelled representative. On fixed
supports every literal quotient map reconstructs the subgroup.
A quadratic saving in the labelled count absorbs the difference
between the two benchmarks, which is $2^{O(n\log(n+2))}$.

For any actual orbit of growing width, use the uniform estimate
below. At the remaining bounded widths, choose a minimal block
system for an imprimitive action. Nonaffine primitive local actions
and actions on physical pairs are treated below. The remaining
affine primitive actions and affine local actions are covered
by the [affine fibre comparisons](affine_orbits.md),
with the natural Frobenius-five action counted separately.
The exceptional binary pair cases use the eight-point and
cyclic-four arguments. What remains has only binary actions,
natural $C_3,A_4,S_3$ and fixed points. Count the natural $C_3,A_4$
packet, then the excess $S_3$ and fixed point markers.

### Large orbit widths

For finite groups $G,J$ define
$$
Z_J(G)=\sum_{N\trianglelefteq G}|\operatorname{Epi}(J,G/N)|.
$$
Let $U\le S_w$ be transitive. If $U$ is imprimitive, choose a minimal system of $s$ blocks of size $r$, with $rs=w$, primitive block stabilizer action $P\le S_r$, and faithful block image $L\le S_s$. If $U$ is primitive, put $L=1$. There are functions $\epsilon(w)\to0$ and $\beta(w)=o(w^2)$, uniform over $U$, such that for all $J\le S_b$,
$$
Z_J(U)\le Z_J(L)\,
2^{\epsilon(w)wb+\beta(w)+O(w\log^2(w+b+2))}.
\tag{2}
$$
The comparator has degree at most $w/2$ in the imprimitive case and is trivial in the primitive case.

#### Elementary abelian layers

Consider one elementary abelian normal layer $A$ of a quotient $G$ of $U$, and
write $Q=G/A$. For a normal subgroup $N\trianglelefteq G$, fix $I=N\cap A$,
$D=NA/A\trianglelefteq Q$. In $G/I$, the subgroup $N/I$ maps isomorphically onto
$D$ and centralizes $A/I$, by normality and the trivial intersection. If one
normal complement exists, any other differs from it by a $Q$-equivariant map
$A_p(D)\to A/I$. This follows by comparing the two group sections over $D$,
using the trivial action of $D$ on $A/I$ and conjugation equivariance under
$G/I$. By duality such maps are determined by the images of any generators of
$(A/I)^*$ as a $Q$-module. Write $d_*$ for an upper bound on that number. Since
$D$ is a quotient of a subgroup of the original $S_w$, $d_p(D)\le w/p$. Thus
each $I,D$ has at most $p^{d_*w/p}$ normal lifts $N$.

Fix also an epimorphism $\theta:J\to B=Q/D$, and consider its lifts to $G/N$. A nonempty set of homomorphic lifts is a torsor under $Z^1(J,A/I)$. With $F=\ker\theta$, the degree-one inflation-restriction sequence and the bound on coboundaries give
$$
|Z^1(J,A/I)|\le |A/I|^{1+d(B)}
     |\operatorname{Hom}(F,A/I)^J|
\le |A|^{1+d(U)}p^{d_* b/p}.
$$
The second inequality again uses dual module generators and $d_p(F)\le b/p$. The $J$-action on the target factors through the full quotient $B$, so its module generator number equals that for the inflated $U$-action. Summing over $I$, and over $D,\theta$ in the single sum $Z_J(Q)$, bounds the contribution of the layer by
$$
Z_J(G)\le Z_J(Q)\,\#\{I\}\,
  |A|^{1+d(U)}\,p^{d_*(w+b)/p}.
\tag{3}
$$

The Lean proof counts subgroups of $J\times G$ above a fixed subgroup of
$J\times Q$. Such a lift is determined by its restriction over the identity of
$Q$ and by one choice in $A$ for each generator of $Q$. Characters of $A$
and their conjugates distinguish the restrictions over a given invariant
intersection $I$. The same characters determine $I$. This gives
$Z_J(G)\le Z_J(Q)|A|^{d_*+d(Q)}p^{d_*\lfloor b/p\rfloor}$.
For a nontrivial elementary abelian chief factor there are at most two choices
of $I$, and the conjugates of any nonzero character separate $A$.
[Counting lifts](../Erdos1162/OrbitKernelComparison.lean)

#### Semisimple layers

Suppose $A=\prod_i S_i\trianglelefteq G$ is a direct product of nonabelian simple groups. For $N\trianglelefteq G$ the same $I,D$ description now determines at most one $N$. In $G/I$, $N/I$ centralizes $A/I$ and the centralizer injects into $G/A$, since $A/I$ is centerless. For a fixed top map $\theta$ as above, an epimorphism $J\to G/N$ restricts to an epimorphism $\ker\theta\to A/I$. Once this restriction is fixed, the lift is unique, since the difference of two possible lifts must centralize the onto restriction. The number of different kernels of maps from $\ker\theta$ onto a given $S_i$ is at most $\log|\ker\theta|/\log |S_i|$, because distinct kernels give a quotient $(S_i)^k$ by the subdirect product description for nonabelian simple groups. Each kernel admits $|\operatorname{Aut} S_i|$ maps. Summing over all possible subproducts $I$ therefore gives the factor
$$
Z_J(G)\le Z_J(Q)\prod_i\left(
1+\frac{|\operatorname{Aut} S_i|\,b\log(b+1)}{\log |S_i|}
\right).
\tag{4}
$$
The factor $|\operatorname{Aut}S_i|$ is at most $|S_i|^2$ by the published least-index and outer-automorphism bounds. The total of $\log|S_i|$ over all layers is at most $\log(w!)$, so their combined logarithmic cost is $O(w\log^2(w+b+2))$. [Ballester-Bolinches, Esteban-Romero and Jiménez-Seral, Theorem A(4)](https://arxiv.org/pdf/2203.16976v2#page=4)

#### Application to block actions

For an imprimitive $U$, use the natural faithful embedding $U\le P\wr L$
obtained by transporting coordinate charts across blocks. A chief series $(P_i)$
of $P$ gives $U$-normal layers $U\cap P_i^s$. A semisimple chief factor gives a
semisimple layer. Each coordinate image is normal in the actual local factor, so
it is a subproduct of simple factors. Taking the nontrivial simple coordinate
images gives a subdirect product of nonabelian simple groups and hence a direct
product of diagonals. An abelian chief factor $\mathbb F_p^a$ gives an
elementary layer inside its induced module from a block stabilizer of index $s$.
The conjugation action on the fibre is the actual local action. Any section and
its dual remain sections of induced modules, with the same fibre dimension $a$.

Tracey's module bound gives $d_*\le C a s/\sqrt{\log s}$ uniformly. The same
bound holds for the generators of each submodule $I\le A$. To verify the scope,
lift a section to a submodule, apply the induced-module generator bound there,
and take its quotient. The dual case follows because duals of induced modules
over finite groups are induced from dual modules. Hence the number of choices
$I$ is at most $|A|^{C a s/\sqrt{\log s}+1}$, by padding generating tuples, with
$|A|\le p^{as}$. The primitive composition length bound gives
$\sum_i a_i=O(\log r)$ over the abelian layers, and each $p_i\le r$. Also the
transitive generator bound gives $d(U)=O(w/\sqrt{\log w})$.
[Tracey, Theorems 1.1 and 1.6 and Corollary 4.27](https://pure-oai.bham.ac.uk/ws/files/147250737/transgens1.pdf)
·
[Glasby, Praeger, Rosa and Verret, Theorem 1.3](https://arxiv.org/abs/1712.05520)

The contributions of the elementary-layer bound to the coefficient of $b$, to the normal choices and to the cocycle constants, respectively, are bounded by
$$
O\left(\frac{s\log r}{\sqrt{\log s}}\right),\quad
O\left(\frac{s^2\log^3 r+ws\log r}{\sqrt{\log s}}+s\log^2 r\right),\quad
O\left(s\log^2 r\left(1+\frac{w}{\sqrt{\log w}}\right)\right).
$$
Use $\log p/p=O(1)$ for coefficients with a permutation-quotient rank bound. Divide the first bound by $w=rs$, and the other two by $w^2$. Each tends uniformly to zero as $rs\to\infty$, by separating bounded $r$ from $r\to\infty$, and using boundedness of $\log^2 r/r$ in the last bound. Combining with the semisimple bound proves (2) for imprimitive $U$. For primitive $U$, take its own chief series, with comparator $L=1$. In an elementary chief factor $A$ the only invariant subspaces $I$ are zero and $A$. One may use $d_*\le\dim A=a$, and $\sum a=O(\log w)$. The elementary-layer bound then has slope $O(\log w)$ and logarithmic overhead $O(w\log^2 w)$, using $d(U)=O(w)$. The semisimple bound applies as before. This proves the primitive case.

#### Forward estimates from the envelope

The number of conjugacy classes of transitive actions of degree $w$ is
$2^{o(w^2)}$, from the transitive generator bound and the count of $d$-generated
transitive classes. For every $q\ge1$ the sum of $Z_J(L)^q$ over labelled
exteriors on $b$ points is at most the ordinary subgroup count $s_{b+qv}$. Here
$v$ is a permutation degree of $L$. Realize each ordered tuple of quotient maps
as simultaneous inverse graphs inside $J\times L^q$. On fixed supports the graph
recovers $J$ and each quotient map, including its literal kernel.
[Tracey, Theorem 1.1](https://pure-oai.bham.ac.uk/ws/files/147250737/transgens1.pdf)
·
[Jaikin-Zapirain and Pyber, Theorem 3.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf)

Take $w$ sufficiently large that $\epsilon(w)\le1/64$. When $L$
is trivial the estimate is pointwise, with the Gaussian loss in (1)
giving a strict forward margin. Otherwise add fixed points so that
$w/5\le v\le w/2$. Put $e=w/64$ and $\alpha=v/8+e$.
On exteriors with $Z_J(L)\le 2^{\alpha b}$, the linear exponent
from (2) is at most $3wb/32$. The leading loss in (1) is
$(w-(w\bmod2))b/8+w^2/16$. The orbit-class count,
$\beta(w)=o(w^2)$, and the other $O(w\log^2(n+2))$ costs
then leave a strict loss proportional to $wn$.

For the remaining exteriors use the moment of order
$q=\max(1,\lceil8eb/v^2\rceil)$. The sum of $Z_J(L)$ over this
part is at most $2^{-(q-1)\alpha b}s_{b+qv}$. Also $b+qv=O(n)$
uniformly. Before subquadratic errors, the logarithm of the
normalized hot term is bounded above by
$$
 -\frac{4e^2b^2}{v^2}
  +(\alpha+\epsilon(w)w-w/8)b-\frac{w^2}{16}
  +\frac{v^2}{16}(q-8eb/v^2)^2
 \le -\frac{b^2}{256}-\frac{wb}{32}-\frac{3w^2}{64}.
$$
This uses $\log_2 B_n=n^2/16+O(n\log(n+2))$ and the coarse
ordinary count $\log_2 s_{b+qv}\le (b+qv)^2/16+O(n^{3/2})$.
The displayed negative terms absorb all the errors after choosing
a sufficiently large fixed width threshold. Summing over widths
gives an exponentially small total forward row and a quadratic
hot saving. This leaves finitely many action widths for the fixed-width
comparisons. The choice of moment and this estimate follow Sarid's complete
quotient moment.
[Roney-Dougal and Tracey, Theorem 1](https://arxiv.org/html/2503.05416v1#S1) ·
[Sarid, complete quotient moment](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/general_transfer.tex#L11)

### Fixed-width comparators

For a fixed action on $w$ points put $h(w)=w-(w\bmod2)$. Suppose, for a
comparator $L$ of faithful degree $v$, that
$$
Z_J(U)\ll_U (b+2)^D2^{\eta b}Z_J(L),
\qquad v+8\eta<h(w).
$$
The argument also permits a finite sum of such bounds with different
comparators, including a term with trivial comparator. It applies if
the bounds hold after deleting a set of labelled
exteriors of size $2^{b^2/16-\Omega(b^2)}$. Each such exterior contributes
at most $(b!)^{O_U(1)}$ maps, since a group of order at most $b!$
has a generating set of size at most $\log_2(b!)$. Its normalized
contribution is quadratically small.

Put $e=(h(w)-v-8\eta)/16>0$. On exteriors with
$Z_J(L)\le 2^{(v/8+e)b}$, (1) gives a forward coefficient
$2^{-eb+O_U(\log(b+2))}$. If $L=1$, this covers every exterior.
Otherwise put $q=\max(1,\lceil8eb/v^2\rceil)$. The inverse graph
moment bounds the sum of $Z_J(L)$ above that cutoff by
$2^{-(q-1)(v/8+e)b}s_{b+qv}$. After the fibre bound and normalization
by $B_n$, its base-two logarithm is at most
$$
-\frac{4e^2b^2}{v^2}+O_U(b^{3/2}+b\log(b+2)).
$$
Consequently this action gives an exponentially small class row and
a quadratically small scalar. The large-width estimate already deals
with growing $w$, so the fixed-width constants here suffice for any
of its finitely many remaining widths.

#### Nonaffine primitive local actions

Use the same block notation as in the large-width estimate. Set $s=1$
and $P=U$ for a primitive $U$. If $P$ is nonaffine, its socle $M$ is
$S^a$ for a nonabelian simple group $S$. Indeed minimal normal subgroups
are transitive. Two distinct ones centralize each other and must both
be regular and isomorphic, so they have the same simple factors.
The centralizer of $M$ in $P$ is trivial, since a nontrivial normal
centralizer would contain a minimal normal subgroup of $P$ and
intersect $M$ nontrivially. Thus $P/M$ embeds in
$\operatorname{Out}(S)\wr S_a$.

Write $\ell$ for the least proper subgroup index of $S$ and
$q=|\operatorname{Out}(S)|$. We have $r\ge\ell^a$.
To see this, let $H$ be a point stabilizer in $M$. Suppose $H$
has proper projections in $d$ coordinates and full projections
in $f=a-d$. Its projection to the full coordinates is a product
of diagonals. Its projection to the proper coordinates has no
composition factor isomorphic to $S$, by successively projecting
onto those coordinates and using that the factors are smaller
than $S$. Goursat's lemma splits the two projections in $H$.
There is no singleton diagonal in the full projection, since
$H$ is core-free in $M$. It follows that
$r=[M:H]\ge\ell^d |S|^{f/2}\ge\ell^a$.
The last inequality uses $\ell^2<|S|$.
[Ballester-Bolinches, Esteban-Romero and Jiménez-Seral, Theorem A(4)](https://arxiv.org/pdf/2203.16976v2#page=4)

The regular wreath action gives a faithful degree $u=aq$ for
the comparator $P/M$. If $a\ge2$, then $u\le r/2$ by
$q\le3\log_2\ell$ and $\ell\ge5$. For $a=2,\ell=5$, use
$q\le6$. For $a=2,\ell\ge6$ use $12\log_2\ell\le\ell^2$.
Increasing $a$ preserves the bound. If $a=1,r\ge12$,
then $u\le3\log_2 r<9r/10$. For $5\le r\le11$ the
primitive catalogue gives respective upper bounds
$2,2,2,2,3,4,2$ on $|P/M|$, so use its regular action.
[Dixon and Mortimer, *Permutation Groups*, Tables B.2 and B.4](https://doi.org/10.1007/978-1-4612-0731-3)

Now $U\cap M^s$ is semisimple by the simple-coordinate argument above,
and the quotient embeds in $(P/M)\wr L$ in degree $v\le us$.
In each range $v<h(w)$, since $w=rs$, and the only odd
$w$ with $r\ge12$ have $w\ge13$. The semisimple bound (4)
gives $\eta=0$ in the fixed-width comparison. This treats every
remaining nonaffine primitive local action.

#### Actions on physical pairs

Suppose $U$ preserves $s$ pairs and has transitive pair image $P$.
The elementary binary kernel is a submodule of the pair permutation
module. For each normal quotient $U/N$, the kernel over the corresponding
literal quotient of $P$ is a subquotient of that module. Let $g$
bound the number of generators of any such dual kernel, with
the action inflated to $P$.

The large-width comparison for the actual flip kernel embeds the
permutation module into the module induced from a point stabilizer. For
groups below the generator cutoff the comparison is summed over all local
groups and placements.

If an odd prime $p$ divides $s$, a Sylow $p$-subgroup of $P$ has no
fixed points, since a point stabilizer has smaller $p$-part. Its orbits
have size at least $p$, and each gives a cyclic permutation module.
The restriction is semisimple, so every subquotient of it is generated by
at most $s/p$ elements. The permutation module is self-dual, so this also
bounds $g$. If $s=2^k$ with $k\ge3$, a Sylow $2$-subgroup
is transitive by orbit-stabilizer. Tracey's soluble transitive bound
applied to its permutation module gives
$g\le\binom{k}{\lfloor k/2\rfloor}<s/2$ for every submodule
and hence every subquotient.
[Tracey, Definitions 1.4 and 1.5 and Theorem 1.6](https://pure-oai.bham.ac.uk/ws/files/147250737/transgens1.pdf#page=3)

At $s=4$, a transitive pair image containing a four-cycle
has cyclic sections by restriction to the regular four-cycle.
Its permutation module is the regular module of $\mathbb F_2[C_4]$,
whose submodules form a chain of cyclic ideals. For $P=A_4,S_4$,
the constants and even-weight subspace give the only proper nonzero
submodules. The orbit of a vector of weight one or three spans the
full module, and the orbit of a weight-two vector spans the
even-weight subspace. These submodules are cyclic, so one can take $g=1$.
The remaining transitive image at $s=4$ is the regular $V_4$.
At $s=2$ the physical transitive actions are $V_4,D_8,C_4$,
of which the first two are critical. The case $s=1$ is the critical pair.

Whenever $g<s/2$, fix $\delta>0$ small enough that
$s+8g(1/4+\delta)<2s$. For a map $\theta:J\twoheadrightarrow B$
to a literal quotient of $P$, put $F=\ker\theta$. Call an exterior
exceptional if any such $F$ has $d_2(F)>(1/4+\delta)b$, where
$d_2(F)=\dim_{\mathbb F_2}\operatorname{Hom}(F,C_2)$.
For $t=\max(1,\lceil2\delta b\rceil)$, inverse graphs of $t$ unrestricted
binary characters show that the number of these $F\le S_b$ is at most
$$
2^{-(1/4+\delta)bt}s_{b+2t}
\le 2^{b^2/16-\delta^2b^2+O(b^{3/2})}.
$$
Here one includes the zero character in the graph count. Each such $F$
has at most $(b!)^{|P|}$ overgroups of index at most $|P|$, by choosing
coset representatives. Thus exceptional exteriors have the required
quadratic deficit for fixed $s$.

Fix a literal quotient of $U$ and a top map $\theta$ on a
remaining exterior. The restriction of a lift to $F$ is
equivariant into the elementary kernel. Dualizing, the images of
$g$ module generators have at most $2^{g d_2(F)}$ choices.
Choosing images of a fixed set of coset representatives costs only
a constant depending on $U$. Summing over the literal quotients of $U$
and their corresponding top maps gives
$$
Z_J(U)\ll_U 2^{g(1/4+\delta)b} Z_J(P).
$$
Apply the fixed-width comparison with $v=s$. This covers all
fixed-width pair actions with $s\ge3$ except the regular $V_4$
top on four pairs. The degree-four cyclic orbit and the
remaining four-pair actions are binary.

#### Central kernels of exponent four with a cubic top

Consider a width-sixteen action $U$ with a map onto $T=C_3$ or
$S_3$ and kernel $K$. Suppose $Z\le K$ is central in $U$ and embeds
in $C_4^c$. Assume $K/Z$ is an $\mathbb F_4$-linear subspace of
$\mathbb F_4^d$, with a lift of a cubic generator acting by the
scalar $\omega$ of order three. Here $c,d\le3$, as in the
central-$C_4$ sector of Sarid's exceptional pair-action analysis.
[Sarid, central-$C_4$ complete source bound](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/exceptional_pair_lifts.tex#L1093)

For a literal normal subgroup $N$ of $U$, let $B$ be the
corresponding quotient of $T$. If $B$ loses the cubic subgroup,
choose an element of $N$ projecting to its generator. Its commutator
with $k\in K$ has active image $(\omega-1)(kZ)$, which runs over $K/Z$.
It follows that the image of $K$ in $U/N$ is the image of $Z$.
That image embeds in $C_4^c$. If the cubic subgroup survives then
$N\le K$, and $K/(ZN)$ is an $\mathbb F_4$-linear quotient of $K/Z$
with the same scalar action. Again the image of $Z$ embeds in $C_4^c$.

Fix an onto top map $\theta:J\to B$, and fix images of
representatives of $J/F$ with $F=\ker\theta$. In the killed
case the restriction to $F$ has at most $|\operatorname{Hom}(F,C_4)|^c$
choices. In the surviving case the restriction gives an active map
$\alpha:F\to\mathbb F_4^d$, padding with zero coordinates, satisfying
$\alpha(gfg^{-1})=\omega\alpha(f)$ for a chosen cubic lift $g\in J$.
For each $\alpha$ with a lift, compare every restriction over it
to one fixed choice of restriction. The difference is a central
character $\beta:F\to C_4^c$, invariant under conjugation by $g$
because the representative images are fixed.

Pad both arrays to length $\max(c,d)$. For a nonzero binary
linear form $\lambda:\mathbb F_4\to\mathbb F_2$, encode each
coordinate pair by the $C_4$ character $\gamma=\beta+2\lambda\alpha$.
The sum of this character over the three conjugates by
$1,g,g^2$ is $3\beta$. This determines $\beta$, and the two
independent forms $\lambda,\lambda\circ\omega$ then recover $\alpha$.
Thus each fixed top map and choice of representatives contributes
at most $|\operatorname{Hom}(F,C_4)|^{\max(c,d)}$ restrictions.
The bound remains valid without assuming the original extension splits.

The largest abelian $2$-quotient of $F\le S_b$ has order at most
$2^{b/2}$, which also bounds $|\operatorname{Hom}(F,C_4)|$.
Summing over the fixed finite choices for $U$ yields
$Z_J(U)\ll_U 2^{3b/2} Z_J(T)$. The same bound applies to a sum
restricted to accepted literal axes if the structural conditions are
given separately for those axes, keeping $C_3$ and $S_3$ as separate
comparators.

For the labelled bound, split the exteriors at $t=2^{\lfloor b/3\rfloor}$
in the count $Z_J(T)$. The lower part costs at most
$O_U(2^{11b/6})$ times the subgroup count in degree $b$. In the
upper part, the two-copy moment bounds $\sum_J Z_J(T)^2$ by the
subgroup count in degree $b+6$. Division by $t$ leaves a cost
$O_U(2^{7b/6})$. The benchmark loses eight and five binary
dimensions at these two degrees, respectively. Their exponential
rates in $b$ are $2$ and $5/4$, which absorb the respective costs
and polynomial factors from the marked labels. Both degree drops
are even, so the strict savings hold in both ambient parities.
[Kovács and Praeger, Theorem, p. 283](https://msp.org/pjm/1989/136-2/pjm-v136-n2-p05-s.pdf#page=2)

### Frobenius-five orbits

Let $F_{20}=\mathbb F_5\rtimes\mathbb F_5^\times$ in its natural
degree-five action. Fix a representative $J\le S_b$ of an exterior
class, where $b=n-5$. Goursat's lemma bounds the number of classes
over it by the complete literal fibre
$$
 Z(J)=\sum_{N\lhd F_{20}}|\operatorname{Epi}(J,F_{20}/N)|.
$$
Every nontrivial normal subgroup of $F_{20}$ contains its
translations. Indeed a normal subgroup meeting them trivially
centralizes them, and their centralizer is the translation
subgroup itself. The resulting cyclic quotient epimorphisms sum
to $|\operatorname{Hom}(J,C_4)|$.

An epimorphism onto $F_{20}$ restricts to a nonzero homomorphism
$\lambda:J'\to\mathbb F_5$ on the commutator subgroup. Conjugation
on $\lambda$ determines its scalar character
$\theta:J\to\mathbb F_5^\times$. Two lifts with the same restriction
differ by a crossed homomorphism on the abelian group $J/J'$
with action $\theta$. For any $g$ with $\theta(g)\ne1$,
commutativity and the cocycle identity determine the difference
from its one value at $g$. Thus at most five epimorphisms have
the same $\lambda$. The abelian $p$-quotient bounds on $J$ and
$J'$, both acting on $b$ points, give
$$
 Z(J)\le 2^{b/2}+5\cdot 5^{b/5}\le 6\cdot 2^{b/2}.
$$
[Kovács and Praeger, main theorem, p. 283](https://msp.org/pjm/1989/136-2/pjm-v136-n2-p05-s.pdf)

If $n$ is even, the removal drops the benchmark rank by three.
The Gaussian factor in $B_b/B_n$ is $2^{-3b/4+O(1)}$ and
the coefficient ratio costs $n^{O(1)}$. The uniform fibre bound
gives an exponentially small row to $A_b^*$ for this orbit type.

If $n$ is odd, the rank drops by two and the Gaussian factor is
$2^{-b/2+O(1)}$. The uniform fibre bound and coefficient ratio
together cost only a polynomial after normalization. For
noncritical exteriors, an exponential even-degree remainder
bound at $b$ would absorb this polynomial factor. An even-degree
bound expressed in smaller target degrees would keep those terms
strictly forward after substitution.

A critical exterior at even $b$ is a $2$-group, so it has no
epimorphism onto $F_{20}$ and $Z(J)\le |J|$. Put $r=b/2$.
In the ideal critical-class model the kernel dimension is at
most $49r/100$ outside exponentially small probability by the
low-defect factorial estimate. The binary subspace dimension
is at most $101r/200$ outside probability $2^{-\Omega(r^2)}$
by the Gaussian binomial bound. The ideal order is therefore at
most $2^{199r/200}$ outside exponentially small probability.
The total variation estimate carries this order bound to
actual critical classes. Use this smaller order bound for
the generic critical classes and the uniform fibre bound for
the exceptional ones. Both terms are exponentially small in
the class benchmark.

### Natural three-cycle and alternating-four orbits

In the allowed alphabet, delete all $c$ regular $C_3$ orbits and all
$t$ natural $A_4$ orbits, where $w=3c+4t>0$. Fix a representative
$J$ of the exterior class on $b=n-w$ points. Its orbit actions
are binary, natural $S_3$, or trivial. Every homomorphism
$J\to C_3$ is trivial. To see this, filter $J$ by the successive
kernels of projections onto its orbits. Each successive quotient
is a normal subgroup of a full local action. Starting from the
trivial kernel, an invariant ternary character on that quotient
vanishes. For a binary action the quotient is a $2$-group. For
$S_3$ the only additional possibilities are $A_3$ and $S_3$.
Conjugation by a transposition inverts $A_3$, and $S_3$ has
no ternary character.

The packet has binary kernel $V=(\mathbb F_2^2)^t$ and ternary
quotient $\mathbb F_3^{c+t}$. Quotient the subgroup by its
intersection with $V$ to get an image in $J\times\mathbb F_3^{c+t}$.
Goursat's lemma makes that image $J\times B$ for some subspace
$B\le\mathbb F_3^{c+t}$, since every nontrivial quotient of $B$
would give $J$ a ternary character. The number of choices
for $B$ is $O(3^{(c+t)^2/4})$.

For a given $B$, the intersection $W$ with $V$ is $B$-invariant.
Full projection to the natural $A_4$ orbits makes each
two-dimensional coordinate a nontrivial simple $B$-module.
The action is semisimple because $|B|$ is odd. On an isotypic
part of multiplicity $h$ its invariant subspaces are subspaces
of $\mathbb F_4^h$. Thus the number of possible $W$ is bounded
by $2^{t^2/2+O(t)}$, using the Gaussian subspace bound and
$\sum h^2\le t^2$.

For a given $B,W$, lifts correspond to complements over $J\times B$
in the quotient by $W$. The product action splits, so those
complements are graphs of cocycles in $V/W$. A cocycle restricts
to zero on $J$, since $J$ acts trivially and commutes with $B$,
whose invariant subspace in $V/W$ is zero. A cocycle on $B$ is
principal by averaging over the odd-order group. Hence at most
$4^t$ lifts are possible.

For labelled subgroups, Lean obtains the same quadratic exponent by choosing a
Sylow $3$-subgroup of the packet. The binary kernel is determined by its values
on a set of pivot coordinates. On each pivot, the action is transitive on the
three nonidentity elements of the Klein four group. Thus a map from one pivot
to another coordinate has at most four choices, which gives at most
$2^t4^{\lfloor t^2/4\rfloor}$ kernels. The packet has ternary abelianization
and the exterior has binary abelianization. A common quotient is solvable
and has trivial abelianization, so the subgroup splits between the two
supports. Marking just the deleted labels counts all placements. [Pivot count](../Erdos1162/PacketKernels.lean) · [Group splitting and packet count](../Erdos1162/MixedTernaryPacket.lean)

The total literal fibre over this one exterior representative
is at most
$$
 2^{(2/5)(c+t)^2+t^2/2+O(c+t)},
$$
using $\log_2 3<8/5$. Each class has a representative on the fixed
packet and exterior supports. The difference between $w^2/16$ and
the quadratic part of the exponent is
$$
 \frac{13}{80}c^2+\frac{7}{10}ct+\frac{1}{10}t^2
 \ge \frac{w^2}{160}.
$$
The remaining Gaussian loss in (1) is at least $wb/12$.
Together these absorb the $O(w\log(n+2))$ error uniformly.
Summing over at most $(n+1)^2$ parameter pairs gives an
exponentially small row to smaller complete class counts.

### Extra symmetric triples and fixed points

In the alphabet of binary actions, natural $S_3$ and fixed points,
write $g,f$ for the numbers of triples and fixed points.
The quotient by the product of the ternary kernels is binary
and has $g$ nonzero sign characters. Collapse equal sign
characters, realizing each distinct one on a pair. This gives
a fixed-point-free binary group on $m=n-3g-f+2q$ points with
$q$ marked pairs, where $q$ is the number of distinct signs.

The ternary intersection splits into sign isotypes by
semisimplicity. It projects fully on every coordinate, as can
be seen by taking a power of two of a lift of a three-cycle.
The power kills every binary component and keeps a nontrivial
element on the chosen triple. In an isotype of multiplicity $a$,
the intersection is a subspace $W\le\mathbb F_3^a$ with full
coordinate projections. The lifts at fixed $W$ are complements
in the quotient over the binary image. They differ by cocycles,
all of which are principal because the binary image has order
prime to three. There are at most $3^a$ choices and exactly
one when $a=1$, since then the intersection is the whole
isotype. For $a\ge2$, Gaussian subspace counting bounds the
number of choices of $W$ and lifts together by
$$
 2^{(\log_2 3)(a-1)^2/4+O(a-1)}.
$$

Fix a representative of the binary class on $m=2M$ points.
There are at most $\binom Mq$ choices of its marked pair set.
Order the chosen pairs and assign a composition of $g$ into
$q$ positive multiplicities. With $k=g-q$, each composition
contributes at most $2^{(\log_2 3)k^2/4+O(k)}$ literal lifts
by summing the isotype exponents. The number of compositions
is at most $2^g$, including the empty composition when $g=0$.
Standard locations for the restored triples and fixed points
give representatives of all source classes.

Put $n=2N+\varepsilon$ and $D=(g+f-\varepsilon)/2$. Then
$M=N-D-k$, $q\le g\le 2D+1$ and $0\le k\le\min(2D,N-D)$.
For $D\ge1$ the Gaussian factor and the fibre exponent give
$$
 Q=-N(D+k)/2+(D+k)^2/4+(\log_2 3)k^2/4
 \le -13ND/60.
$$
Indeed, using $\log_2 3<8/5$, the quantity $60Q+13ND$ is at
most $15D^2+30Dk+39k^2-17ND-30Nk$. For $3D\le N$ this last
expression factors as
$$
 -(17D+30k)(N-3D)-(2D-k)(39k+18D).
$$
For $3D\ge N$ it equals
$$
 -(3D-N)(9N-8D)-(N-D-k)(39k+9(N-D)).
$$
Both expressions are nonpositive on the stated domain.
The coefficient ratio $c_{2M}^*/c_n^*\le N^{D+k}$, pair
markings and compositions cost $O(D\log(N+2))$. Summing over
the positive defect parameters gives an exponentially small
row to smaller binary class counts.

When $D=0$ in odd degree, the only possibilities are a single fixed point or a
single $S_3$ orbit. In the latter case its independent $A_3$ is forced, and
quotienting by it gives a binary class on $n-1=2N$ points with one marked pair.
Given the binary group and marked pair, full inverse image uniquely restores
the original action on that triple. The normalizers induce the trivial action
on the quotient of the triple and the pair, so the marked correspondence is
conjugacy-equivariant. There are at most $N$ marks for any binary class. A
fixed point gives one more unmarked class. Noncritical even actions remain
noncritical under either collapse. As $B_{n-1}\le B_n$, these odd error terms
are bounded by $N+1$ times the relative fixed-point-free binary error at degree
$n-1$.

### Noncritical fixed-point-free binary classes

A transitive binary action has an invariant system of pairs given by a
central involution, which acts fixed-point-freely by transitivity and
faithfulness. The pair estimate and the large-width estimate together
cover all binary orbits of width at least 16. At width two every orbit
is critical. At width four only the regular cyclic action is noncritical.

#### Eight-point actions

The four-pair estimate already covers any pair image containing a four-cycle.
Consider the remaining regular $V_4$ image $P$ on the pairs.
The pair permutation module is the regular ring
$$
R_0=\mathbb F_2[x,y]/(x^2,y^2),
$$
with translations $1+x,1+y$. Let $W=U\cap R_0$ in the physical
embedding $U\le R_0\rtimes P$. Write $Z=(xy)$ for the socle and
$A=(x,y)$ for the augmentation ideal. Any nonzero proper ideal
contains $Z$ and lies in $A$. A two-dimensional ideal has a basis
of a nonzero linear direction modulo $Z$ and the vector $xy$.
Some translation adds $xy$ to the first vector. Thus this ideal
and its dual are cyclic, and all their subquotients are cyclic.
The same holds for a one-dimensional ideal. These cases use the
fixed-width pair comparison with $g=1$.

If $W=A$, the image of $U$ modulo $A$ is the graph of a binary
character of $P$, because $R_0/A$ is central. The zero character
gives the critical $E_8$ action. For a nonzero character choose
the translations so that the character is one on $1+x$ and zero
on $1+y$. The lifts $a=(1,1+x)$ and $b_0=(0,1+y)$ belong to $U$.
The top acts faithfully on $A$, and $A^P=Z$, so the center of
$U$ is $Z$. A finite binary group with center of order two has
a faithful irreducible complex representation. Induce the nontrivial
character of its center and take an irreducible constituent. Its
kernel is trivial, since every nontrivial normal subgroup of a
binary group meets the center. Given an epimorphism from $J$ to
$U$, the pullback of this irreducible character determines its
kernel, with at most $|\operatorname{Aut}U|$ maps per kernel.
Consequently the identity normal axis of $U$ has fibre
$O_U(5^{b/3})$ by the permutation group conjugacy class bound.
Its slope $(\log_2 5)/3$ is less than $8/8$.
[Garonzi and Maróti, Theorem 1.1](https://arxiv.org/abs/1407.5827)

In $U/Z$, the image $A/Z$ is central and
$a^2=x$, $b_0^2=1$, and $[a,b_0]=y$, where $x,y$ here
denote the two independent elements of $A/Z$. In particular the
center of $U/Z$ is $A/Z$. The subgroup generated by $b_0,y$
is elementary abelian of order four, and the quotient by it is
$C_4$ generated by the image of $a$. The action of $C_4$ on that
kernel is a nontrivial transvection. Its dual is cyclic, so the
fixed-width pair counting argument, with comparator degree four
and one dual generator, handles epimorphisms into $U/Z$.
If $N\trianglelefteq U$ has $N\cap A=1$, it centralizes $A$,
so faithfulness of the top on $A$ gives $N=1$. If $N\cap A=Z$,
then $N=Z$ because any nontrivial normal subgroup of $U/Z$
meets $A/Z$. In every other case the remaining elementary
pair kernel has dimension at most one. This handles all
normal axes of the nonzero-character graph.

Finally, if $W=R_0$ then $U=R_0\rtimes P$. For
$I=N\cap R_0$, the dual of $R_0/I$ identifies with the ideal
annihilating $I$, using the perfect pairing given by the
$xy$ coefficient of a product. It is cyclic except when $I=Z$,
when it is $A$. The center of $(R_0\rtimes P)/Z$ is $A/Z$.
Indeed a nontrivial translation changes the constant basis
vector by a nonzero linear direction, and an element of
$R_0/Z$ commutes with every translation exactly when its
constant coefficient is zero. Therefore $I=Z$ forces $N=Z$.
In this quotient use the constant coefficient of the
$R_0/Z$ coordinate as the map onto $C_2$. Its kernel
$(A/Z)\times P$ is elementary abelian of order sixteen.
A single odd flip acts on it with two length-two Jordan
blocks, sending each of the two pure translations to itself
plus the corresponding linear direction. Thus the dual
has two generators and the comparator has degree two.
The strict gap $2+8\cdot2(1/4+\delta)<8$ holds for small
$\delta>0$. This gives the last normal axis and covers all
noncritical eight-point orbits.

#### Cyclic fours among critical orbits

It remains to count the groups with all orbit actions critical or
regular $C_4$, with at least one cyclic four. Let $n=2N$, with
$a\ge1$ cyclic fours, and let $r=N-2a$ be the rank of the binary
quotient of the remaining critical actions. Their central kernel
has rank $c\le r/2$. The full elementary quotient has rank
$M=r+a=N-a$, and the full central kernel has rank $c+a$.
If $a\le\sqrt N/4$, the direct small-support estimate applies
with noncritical support $4a$. Assume now $a>\sqrt N/4$.

For a fixed physical profile, count $k$-dimensional subspaces in the
elementary quotient using injective maps from $\mathbb F_2^k$ and
dividing by $|\mathrm{GL}_k(\mathbb F_2)|$.
Let $L$ be the annihilator of the exact central intersection
of a lift. Write $t=\dim(L\cap(\mathbb F_2^a)^*)$ for its
intersection with the cyclic-four dual coordinates and
$j$ for the dimension of its projection to the critical
central dual. There are
$$
\left[{a\atop t}\right]_2 \left[{c\atop j}\right]_2 2^{(a-t)j}
$$
choices for $L$. The $t$ pure cyclic-four square conditions
impose independent linear constraints on the cyclic-four
component maps, reducing the count by $2^{kt}$.
Their linearity follows from the square map of $C_4$ over
its quotient $C_2$. For the remaining $j$ equations,
choose pivot critical blocks. After imposing the cyclic-four
constraints and fixing the other critical block maps, each
pivot has a prescribed square form on $\mathbb F_2^k$.
Each full block map has kernel equal to the radical of the
corresponding polar form, since that block has nondegenerate
polar form. Hence at most a fixed number of onto maps per
pivot can give the prescribed form. Each pivot block has
rank at least two, so the reduction is at least
$2^{2kj-O(j)}$. Given a splitting, all splittings differ by
a map into the remaining central kernel, yielding $2^{k(t+j)}$
choices.

Apply the Gaussian binomial bound and sum over $k$ by completing
the square in $k(M-k-j)$. At fixed $t,j$ the exponent above
$M^2/4$ is bounded by
$$
t(a-t)+j(c+a-t-M/2)-3j^2/4+O(j).
$$
Writing $u=t-a/2$ and using $c\le r/2$, this is at most
$a^2/4-(u+j/2)^2-j^2/2+O(j)$. The Gaussian sums over $t,j$
are uniformly bounded. Thus the literal fibre on a fixed
profile is $O(2^{(M^2+a^2)/4})$. There are at most $n!$
placements per physical profile and polynomially many
profiles. Relative to $B_n$, the saving in the exponent is
$a(N-a)/2-O(n\log(n+2))=\Omega(N^{3/2})$, since
$\sqrt N/4<a\le N/2$. Counting labelled placements bounds the
number of classes in this range.

The binary sector therefore has an exponentially small forward row
to smaller complete class counts and an exponentially small scalar.
The odd $D=0$ estimate for extra markers has a polynomial factor
multiplying the even binary remainder. An exponential bound on
that remainder would absorb the factor.

## Conditions for an exponential class recurrence

Let $E_n^*$ be the number of noncritical classes divided by $B_n$.
Suppose a covering of all noncritical classes gives nonnegative coefficients
in a recurrence of the form
$$
 E_n^*\le\eta(n)+\sum_{m<n}K(n,m)A_m^*,\qquad
 \eta(n)+\sum_{m<n}K(n,m)=O(2^{-cn})
$$
for a common $c>0$. If the remaining critical contribution tends to one,
the bound on the row sum first gives boundedness of $A_n^*$ by induction.
Substitution then yields $E_n^*=O(2^{-cn})$. This deduction takes the
covering and summed bound as hypotheses. The small-support comparison
above concerns even ambient and exterior degrees and the stated range
$b\le(2-\zeta)\sqrt m$. A full exponential labelled recurrence would
require estimates for both parities and the full range of support sizes,
with the placement and marker factors included in its row sum.
[Checked labelled counting recurrence](subgroup_count_and_order.md#the-checked-counting-recurrence)

The case list, notation, and most fibre bounds and constants follow Sarid's
manuscript, with the inputs credited above. Plasma AI restated the estimates
for conjugacy classes and introduced the class benchmark used here. It gave
different proofs for the eight-point binary actions, which Sarid settles by
finite certificates, and for the sixteen-point affine blocks. These notes
record the lineage of the argument; the Lean development is the proof of
record.
