# Counting symmetric-group subgroups and their order laws

Let $N_n$ count the subgroups of $S_n$ on $n$ labelled points, and choose
$H_n$ uniformly from these subgroups. Put $R=\lfloor n/2\rfloor$ and
$\varepsilon=n-2R$. The benchmark $M_n$ is Sarid's $L_n$, given by
$$
 G_R(z)=\sum_{k=0}^R {R\brack k}_2 z^k,\qquad
 c_n=[y^R](1+y/6)^\varepsilon\exp(y/2+y^2/6+y^4/384),\qquad
 M_n=n!G_R(1)c_n.
$$
Here ${R\brack k}_2$ counts the $k$-dimensional subspaces of $\mathbb F_2^R$.
[Benchmark in Lean](../Erdos1162/CountingFormula.lean) ·
[Sarid, equation (1.2)](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf#page=3)

For $n\ge2$ let $r=r_n$ be the unique positive root of
$$
 R=r/2+r^2/3+r^4/96.
$$
The compared statements allow any real sequence satisfying the positivity and saddle
conditions from $n=2$ onward. The entries at $n=0,1$ are arbitrary. Set
$\mu_n=3R/4+r^2/24-r/8$ and $\sigma_n=r/\sqrt{24}$. Write $\Phi$ and $\varphi$
for the standard normal distribution function and density, respectively.
[Compared statements](../Challenge.lean#L102-L162) · [Saddle estimates](../Erdos1162/Saddle.lean)

The counting proof follows Amir Sarid's critical family, lower-bound
construction, orbit-deletion method and boundedness induction. In places,
the Lean proof also follows the statements and names of lemmas in Sarid's
Lean formalization.

## Results proved in Lean

The Lean development is the proof of record.

The proof gives $N_n/M_n\to1$ and, for each real $t$,
$$
 \Pr\left(\frac{\log_2|H_n|-\mu_n}{\sigma_n}\le t\right)\longrightarrow\Phi(t).
$$
Applying the compared concentration transfer to the proved count gives
$\log_2|H_n|/n\to3/8$ in probability. Since $r_n\sim(48n)^{1/4}$, the
Gaussian fluctuation scale is proportional to $n^{1/4}$.
[Compared theorems](../Solution.lean) ·
[Concentration argument](order_law.md)

For every $\delta>0$, eventually there are at least $(1-\delta)M_n$ subgroups.
At or below a standardized logarithmic threshold $t$, the eventual lower bound
on the number is $(\Phi(t)-\delta)M_n$. The full-projection embedding proves
both lower bounds without a total-count upper bound.
[Lower bounds in Lean](../Erdos1162/FinalAssembly.lean#L43-L72)

## Earlier counting and order results

Max Marquardt's notes, pinned on September 23, 2026, identify the four
rank-maximizing even actions and their generating function
$\exp(x^2/2+x^4/6+x^8/384)$. His odd-degree model uses the one-fixed-point
family and a family with a distinguished triple, on which the $S_3$ action
is typical. The two parity formulas he records under unproved typicality
premises yield $M_n$ above after substituting $y=x^2$ and simplifying the
placement factors. In the restricted even-degree model, his saddle heuristic
predicts the same correction $r^2/24-r/8$ to the center, leading variance
$r^2/24$, and $n^{1/4}$ scale. His Conjecture 9.3(ii) proposes concentration
at $3/8$ for a uniform subgroup of $S_n$.
[Marquardt, §9.1](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L389) ·
[§§9.6–9.8](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L460-L503)

Amir Sarid's manuscript, *Precise asymptotics for subgroups of the symmetric
group*, states the stronger estimate $N_n/L_n=1+O(2^{-cn})$ for a common
$c>0$ in both parities. Sarid submitted the counting result to Bloom's
problem database on October 1, 2026. As of November 25, 2026, it is listed
there as a proof claim and awaits independent review. The Lean proof
establishes the relative limit, without a rate, using a recurrence with a
vanishing row sum.
[Sarid, Theorem 1.3](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf#page=4) ·
[Bloom's proof-claims tab](https://www.erdosproblems.com/forum/thread/1162/proof-claims#proof-claim-381)

Roney-Dougal and Tracey give the quantitative coarse upper bound
$N_n\le 2^{n^2/16+O(n^{3/2})}$ and a high-probability lower bound on the
order of the Sylow $2$-subgroup of a uniform subgroup. Patrick White and
Claude's August 11, 2026 report gives exact order counts and a discrete theta
law in the restricted family of $p$-subgroups with all nontrivial orbits of
size $p$.
[Roney-Dougal and Tracey, Theorems 1 and 6](https://arxiv.org/html/2503.05416v1#S1) ·
[White and Claude, order-refined $p$-orbit slice](https://www.erdosproblemaday.com/day/1162-order-refined-p-orbit-slice)

## The distribution furnished by the critical family

In Sarid's critical family the four possible even orbits are $C_2$ of degree 2,
$V_4$ and $D_8$ of degree 4, and the extraspecial $E_8$ of degree 8. Their
weights for labelled orbit data are $1/2,1/24,1/8,1/384$, from their
normalizers. The corresponding dimensions of the binary quotients are $1,2,2,4$.
In odd degree add either one fixed point or one natural $S_3$ orbit, the latter
of weight $1/6$ and quotient dimension 1.

The regular $V_4$ is normal in $S_4$, and $D_8$ is a self-normalizing Sylow
$2$-subgroup of $S_4$. For the degree-eight action, take the four pairs
indexed by $\mathbb F_2^2$. Let the base group flip an even number of pairs
and let the translation group of $\mathbb F_2^2$ act on the pair indices.
This gives the group $E_8$ of order 32. Its center consists of the identity
and the flip of all four pairs. Commutators of a translation with an even
pattern of flips are constant patterns, and squares are constant patterns
as well, so the central quotient is elementary abelian of rank four.
Every normalizer permutes the four orbits of the central flip. Conversely,
the full wreath product $C_2\wr S_4$ normalizes this action. Permutations of
the four pairs preserve the even base and its translation group, and
conjugation by any base flip changes a translation by an even pattern.
This gives normalizer order $2^4\cdot24=384$.

For multiplicities $(a,v,b,e)$ of the four even actions, and marker
$s\in\{0,\ldots,\varepsilon\}$ indicating the $S_3$ orbit, the constraint is
$a+2v+2b+4e+s=R$. A configuration consists of a partition of the $n$ labels
into blocks, a literal permutation group of the specified type on each
block, and a subspace of the product of their binary quotients. The kernel
of the product quotient has order $2^{b+e}3^s$. The normalizers account
for equivalent placements on a block, and the multiplicity factorials
account for reorderings of same-type blocks. The number of choices of
labelled orbit data at fixed multiplicities is
$$
 \frac{n!}{2^a a!\,24^v v!\,8^b b!\,384^e e!\,6^s}.
$$
Multiplying by $G_R(1)$ subspace choices and summing over the rank
constraint gives exactly $M_n$. The two degree-four weights sum to $1/6$,
which is the quadratic coefficient in the exponential defining $c_n$.
[Sarid, Section 2 and Table 1](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/critical.tex)
· [Exact configuration count in Lean](../Erdos1162/CountingFormula.lean#L23)

Suppose the chosen subspace projects onto each quotient factor. Its full
preimage then projects onto each specified permutation group. These
transitive images recover the blocks as the orbits of the preimage, and
then recover the group on each block. The image in the product quotient
recovers the subspace. Thus these configurations give distinct actual
subgroups.

Any failed projection confines the subspace to the pullback of a hyperplane
in that factor. Each nontrivial factor has at most 15 hyperplanes and there
are at most $R$ such factors. A specified hyperplane of the full quotient
contains $G_{R-1}(1)$ subspaces. The Gaussian binomial product bounds
${R\brack k}_2$ between $2^{k(R-k)}$ and a constant times that quantity,
uniformly in $k$ and $R$. Summing over $k$ gives
$G_R(1)\asymp 2^{\lfloor R^2/4\rfloor}$. The fraction $\delta_n$ of
configurations that fail a projection therefore satisfies
$$
 \delta_n\le 15R\frac{G_{R-1}(1)}{G_R(1)}=O(R2^{-R/2}).
$$
In particular, $N_n\ge M_n(1-\delta_n)$.
[Full-projection embedding](../Erdos1162/ConfigurationEmbedding.lean)
· [Sarid, Lemma 2.1](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/sections/critical.tex)

We may sample an ideal configuration as follows. Sample the profile from the
independent variables
$$
 A\sim\mathrm{Poi}(r/2),\qquad V\sim\mathrm{Poi}(r^2/24),\qquad
 B\sim\mathrm{Poi}(r^2/8),\qquad E\sim\mathrm{Poi}(r^4/384),
$$
and $S=0$ when $\varepsilon=0$, or $S$ Bernoulli with success probability
$r/(6+r)$ when $\varepsilon=1$. Condition these variables on $A+2V+2B+4E+S=R$.
Sample an independent uniformly random subspace of $\mathbb F_2^R$ and let
$K$ be its dimension. The profile weights after conditioning are proportional to
the labelled orbit counts, since the factor $r^{a+2v+2b+4e+s}$ is constant. The
ideal order is $2^{K+B+E}3^S$.
[Labelled configuration law](../Erdos1162/ConfigurationLaw.lean)

Couple the uniform configuration and uniform subgroup samples by matching
each full-projecting configuration to its corresponding subgroup, with
probability $\min(1/M_n,1/N_n)$ on each such pair. The matched orders agree.
The unmatched probability bounds the total variation distance by
$$
 1-\frac{1-\delta_n}{\max(1,N_n/M_n)}
 \le \delta_n+\max(0,N_n/M_n-1).
$$
The proved relative limit makes this bound $o(1)$ uniformly over order events,
including events that depend on $n$. An exponential relative count error would
make this bound exponentially small in $n$.
[Finite coupling in Lean](../Erdos1162/OrderCoupling.lean)

## The checked counting recurrence

The upper count works with actual labelled subgroups. Lean deletes
transitive orbits and uses finite-width comparisons to bound the
remainder after accounting for configurations and separately controlled
families. The proof derives the coarse exponent bound with arbitrary
positive slack from a degree-32 binary profile.
[Labelled orbit deletion](../Erdos1162/OrbitDeletion.lean) ·
[Coarse count in Lean](../Erdos1162/BinaryFixedWordNormalF32.lean#L48) ·
[Separately controlled families](../Erdos1162/RemainingCases.lean)

1. The large-transitive-orbit estimate supplies one fixed cutoff. At that
   cutoff, `exists_bounded_native_frontiers_for_subgroupCountingAsymptotic`
   handles the large-orbit estimates and other counted families and reduces
   the count to three bounded-width forward estimates. These cover the
   remaining even binary family, the remaining even family outside the
   counted configurations, and the remaining odd family outside the
   marker counts. The odd estimate may use the even remainder bounds.
   [Large-transitive-orbit estimate](../Erdos1162/LargeTransitiveOrbitCount.lean#L31) ·
   [Bounded-width reduction](../Erdos1162/NativeBoundedCounting.lean#L95)

2. `native_subgroup_count_asymptotic` supplies the three estimates.
   The binary estimate uses the degree-eight residual comparison. The
   other estimates cover the natural $S_4$ action and the remaining nonbinary
   actions by orbit recognition and their bounded-width forward bounds.
   [Binary estimates](../Erdos1162/BoundedBinaryOrbitAssembly.lean) ·
   [Nonbinary estimates](../Erdos1162/NativeSharpCounting.lean#L112) ·
   [Count assembly](../Erdos1162/NativeSharpCounting.lean#L172)

3. Write $A_n=N_n/M_n$ and $E_n$ for the normalized count still to be
   bounded by the recurrence. For some $C\ge0$ and all sufficiently large $n$,
   the even and odd estimates give
   $$
     E_n\le \frac{C}{(n+1)^2}\left(1+\sum_{m=0}^n A_m\right).
   $$
   The normalized contribution outside this remainder tends to one.
   The coefficient sum is $C/(n+1)\to0$. Choose a common bound of at least
   $4$ for the initial degrees. For large $n$, the row sum is at most $1/2$
   and the contribution outside the weighted sum is at most $2$. At the
   first index to exceed the common bound, every term $A_m$ in the sum is
   at most $A_n$, giving $A_n\le 2+A_n/2$ and hence $A_n\le4$. Substituting
   boundedness gives $E_n\to0$, so $A_n\to1$.
   [Parity recurrence](../Erdos1162/CountingRemainderParity.lean#L30) ·
   [Count partition](../Erdos1162/RemainingRecurrence.lean#L22) ·
   [Weighted recurrence lemma](../Erdos1162/RelativeRecurrence.lean#L28)

The companion notes develop written fibre comparisons for conjugacy classes
and affine actions. Several use external group-theoretic estimates. These
comparisons record the lineage of the orbit-deletion approach. The checked
count uses the labelled recurrence above.
[Class comparisons and source map](orbit_estimates.md) ·
[Affine comparisons](affine_orbits.md)

## The checked Gaussian transfer

In the conditioned Poisson profile put $W=B-V$. The equation defining the
degree gives
$$
 \log_2(2^{K+B+E}3^S)=K+R/4-(A+S)/4+W/2+S\log_2 3.
$$
In the checked conditioning argument, the weight of the degree constraint is
asymptotically constant on the typical light-coordinate range and its required
residue class. The residues of $A$ modulo four are asymptotically uniform,
which lets the centered $W$, scaled by $r/\sqrt 6$, retain its normal CDF
limit. The mean shift from $W/2$ is $r^2/24$ and that from $-A/4$ is $-r/8$.
The remaining fluctuations from $K-R/2$, $A-r/2$, and $S$ tend to zero
after division by $\sigma_n$. This gives the standard normal CDF for each
permitted marker. Averaging over the two marker weights in odd degree
gives the same CDF limit for the whole configuration model.
[Degree conditioning and fluctuation](../Erdos1162/ConditionedLimit.lean#L92) ·
[Order CDF at a fixed marker](../Erdos1162/IdealOrderLimit.lean#L137) ·
[Marker mixture](../Erdos1162/IdealOrderMixture.lean) ·
[Labelled configurations](../Erdos1162/ConfigurationLaw.lean#L28)

The order-preserving embedding transfers the configuration CDF using
$N_n/M_n\to1$. Compare the fraction at or below a standardized logarithmic
threshold and the fraction above it through the embedding. The fraction
of configurations lost through projection failures tends to zero.
[Event transfer](../Erdos1162/CountTransfer.lean#L34) ·
[Gaussian assembly](../Erdos1162/FinalAssembly.lean#L102)

## The degree-conditioned model

Put $L=A+2V+2B+S$ and $\lambda_E=r^4/384$. Let $p_0=(2\pi\lambda_E)^{-1/2}$. For
$L\equiv R\pmod4$ and $|L-\mathbb E L|\le r^{3/2}$, Stirling's formula applied
to the Poisson mass gives uniformly
$$
 \Pr(E=(R-L)/4)=p_0(1+o(1)).
$$
In fact $(R-L)/4-\lambda_E=O(r^{3/2})=o(\sqrt{\lambda_E})$ here. The Poisson
masses are $O(p_0)$ at every integer, and are zero when the congruence fails or
the proposed value is negative.

The exceptional probability $\Pr(|L-\mathbb E L|>r^{3/2}\mid S=s)$ is
$O(e^{-c_1r})$, uniformly over the permitted $s$. For fixed $s$, the centered
logarithmic moment generating function is $O(r^2t^2)$ for $|t|\le1/2$, by the
Poisson formula and the bounded weights 1 and 2. Exponential Markov at
$t=\pm c_2r^{-1/2}$ with a sufficiently small positive constant $c_2$ gives the
bound. Conditioning on $S=s$ shifts the mean by at most one.

The residues of $A$ modulo 4 are uniform up to an exponentially small error.
Indeed, a nontrivial fourth root of unity $\zeta$ has
$|\mathbb E\zeta^A|=\exp((r/2)(\operatorname{Re}\zeta-1))\le e^{-r/2}$.
Independence then gives $\Pr(L\equiv R\pmod4\mid S=s)=1/4+O(e^{-r/2})$. It
follows that
$$
 \Pr(L+4E=R\mid S=s)\sim p_0/4
$$
uniformly in $s$. Therefore the marker probabilities after conditioning are
asymptotic to their original values. In odd degree the fixed-point marker has
probability asymptotic to $6/r$.

## Auxiliary local limit in the model

The difference $W=B-V$ before conditioning has mean $m_W=r^2/12$ and variance
$d_W^2=r^2/6$. Its uniform local limit is
$$
 \Pr(W=j)=\frac1{d_W}\left(\varphi\left(\frac{j-m_W}{d_W}\right)+o(1)\right),
 \qquad j\in\mathbb Z.
$$
Its characteristic function is
$\exp(\lambda_B(e^{it}-1)+\lambda_V(e^{-it}-1))$. In the Fourier integral the
centered function at $t=u/d_W$ converges to $e^{-u^2/2}$. Its modulus is bounded
by $e^{-2u^2/\pi^2}$ throughout $|u|\le\pi d_W$, using $1-\cos t\ge2t^2/\pi^2$
on $[-\pi,\pi]$. Dominated convergence of the Fourier integrals proves the
uniform error, since the remaining oscillatory factor has modulus one.

The Gaussian binomial formula gives $\mathbb E|K-R/2|=O(1)$ uniformly in $R$.
Namely, the probability weight at dimension $k$ is bounded by a constant times
$2^{-(k-R/2)^2}$, using the Gaussian binomial product and the central term for
the denominator.

On $L+4E=R$ the order exponent is
$$
 K+B+E=K+R/4-(A+S)/4+W/2.
$$
Before conditioning on the degree, fix $S=s$. For a proposed exponent $h$, the
equation on the right requires $j=2(h-K)-R/2+(A+s)/2$ as the value of $W$. It is
an integer exactly when $A+s\equiv R\pmod2$. In that case $W=j$ also forces
$L\equiv R\pmod4$, since $B+V\equiv B-V\pmod2$. The unconditioned probability of
this exponent equation together with the residue requirement is consequently
$$
 \mathbb E_{A,K}\left[\mathbf1_{A+s\equiv R\ (2)}\Pr(W=j\mid A,K)\right]
 =\frac{1}{2d_W}\varphi\left(\frac{h-\mu_n}{\sigma_n}\right)
    +o(d_W^{-1}),
$$
uniformly in $h$. Here $d_W=2\sigma_n$, and the Gaussian argument differs
from $(h-\mu_n)/\sigma_n$ by a quantity whose expected absolute value is
$O(r^{-1/2})$, since $\mathbb E|A-r/2|=O(\sqrt r)$ and $\mathbb E|K-R/2|=O(1)$.
Use the bounded derivative of $\varphi$ and the parity probability
$1/2+O(e^{-r})$.

To condition on the degree, multiply the summands by $\Pr(E=(R-L)/4)$. Replacing
this mass by $p_0$ on the correct residue class incurs error $o(p_0/d_W)$
uniformly in $h$. On the central range the error is relative $o(1)$, and the
total point probability above is $O(d_W^{-1})$. Outside the central range the
error is $O(p_0 e^{-c_1r})$. Dividing by $\Pr(L+4E=R\mid S=s)\sim p_0/4$ gives
the uniform local limit for the ideal order exponent $X_n^{\mathrm{ideal}}=K+B+E$.
If $\mathbb P_{\mathrm{ideal},s}$ is the law conditioned on the rank equation and
the fixed marker $S=s$, then
$$
 \sup_{h\in\mathbb Z}\left|
 \sigma_n\mathbb P_{\mathrm{ideal},s}(X_n^{\mathrm{ideal}}=h)
 -\varphi\left(\frac{h-\mu_n}{\sigma_n}\right)\right|\longrightarrow0.
$$
The checked theorem `idealOrder_exponent_local_limit` uses this
degree-conditioned model at any marker sequence with values eventually
in $\{0,1\}$. For labelled configurations,
the admissible marker is $s=0$ in even degree, and $s=0$ or $1$ in odd degree.
The configuration identities relate the joint mass of the exponent and
odd part $3^s$ to the model. They also give a lower bound on the marker
probability.
[Model local limit in Lean](../Erdos1162/IdealLocalLimit.lean#L79) ·
[Configuration identities](../Erdos1162/ConfigurationLocalLimit.lean#L84) ·
[Marker bound](../Erdos1162/ConfigurationLocalLimit.lean#L98)

## Conditional local limit for actual subgroups

Assume in addition that $|N_n/M_n-1|=O(2^{-cn})$ for some $c>0$.
Write $X_n=v_2(|H_n|)$ and $O_n=|H_n|/2^{X_n}$. Under this assumption
the checked transfer proves
$$
 \sup_{h\in\mathbb Z}\left|
 \sigma_n\Pr(X_n=h\mid O_n=3^s)
 -\varphi\left(\frac{h-\mu_n}{\sigma_n}\right)\right|\longrightarrow0,
$$
for any sequence of markers with $s=0$ in either parity and $s=1$ only in odd
degree, for all sufficiently large $n$. The hypothesis gives exponentially
small discrepancies for the joint atom and the marker probability. The
checked lower bound on every admissible marker probability is $1/(3r)$
eventually. Dividing by the marker probability and multiplying by $\sigma_n$
therefore still gives an error tending to zero.
[Lean transfer with the exponential count premise](../Erdos1162/LocalOrderTransfer.lean#L156)

## Arithmetic distribution in the model

For $0\le s\le\varepsilon$, the subprobability generating polynomial for
the ideal exponent $K+B+E$ together with odd part $3^s$ is
$$
 \frac{G_R(z)}{G_R(1)c_n}
 [y^R](y/6)^s
 \exp\left(y/2+y^2/24+z y^2/8+z y^4/384\right).
$$
The formula marks each $D_8$ or $E_8$ kernel by $z$ and then multiplies by the
independent dimension polynomial. All other odd parts have zero mass in this
model.
The coupling bounds the discrepancy for joint order events by $o(1)$ under
the proved count limit.
[Order-event coupling in Lean](../Erdos1162/OrderCoupling.lean#L80)

The counting asymptotic is Sarid's, and the counting proof follows his critical
family, lower-bound construction, orbit-deletion method and boundedness
induction. Plasma AI proved the Gaussian order law for a uniformly chosen
subgroup. Marquardt's heuristic for a restricted even-degree model predicted the
same centering correction and leading variance. Plasma AI wrote the Lean proof,
which in places follows the statements and names of Sarid's Lean lemmas.
