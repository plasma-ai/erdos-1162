# From the Gaussian order law to concentration at three eighths

Let $N_n$ count all subgroups of the symmetric group on $n$ labelled points.
Give each subgroup equal weight. Write $M_n$ for the counting benchmark.
For $n\ge 1$ write $X_n(H)=\log_2 |H|/n$. For $\varepsilon>0$, let
$W_n(\varepsilon)$ count the actual subgroups with
$|X_n(H)-3/8|<\varepsilon$. Marquardt's Conjecture 9.3(ii) proposes
concentration in this window in probability.
[Counting benchmark](subgroup_count_and_order.md) ·
[Marquardt, Conjecture 9.3(ii)](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L475-L503)

For every $\varepsilon,\delta>0$ and all sufficiently large $n$,
$W_n(\varepsilon)\ge (1-\delta)M_n$. If $N_n/M_n\to1$, then
$W_n(\varepsilon)/N_n\to1$ for every $\varepsilon>0$. The first estimate
uses the configuration law and its embedding into the subgroup family.
The checked counting theorem supplies the premise for the probability
limit.
[Concentration theorems](../Erdos1162/OrderConcentration.lean#L100-L125) ·
[Counting theorem](../Solution.lean#L18)

## The configuration model

There are exactly $M_n$ labelled configurations. All but $o(M_n)$ have
full projection onto every prescribed binary quotient factor. The
order-preserving embedding sends those configurations to distinct subgroups
in both parities.
[Counting identity](../Erdos1162/CountingFormula.lean) · [Order-preserving embedding](../Erdos1162/ConfigurationEmbedding.lean)

Put $R=\lfloor n/2\rfloor$. For $n\ge2$, take the unique positive $r_n$ with
$R=r_n/2+r_n^2/3+r_n^4/96$. Set
$\mu_n=3R/4+r_n^2/24-r_n/8$ and $\sigma_n=r_n/\sqrt{24}$. The initial values
$r_0,r_1$ can be arbitrary. For a configuration of model order $m$, write
$Z_n=(\log_2 m-\mu_n)/\sigma_n$. For each real $t$, the fraction of
configurations with $Z_n\le t$ tends to $\Phi(t)$.
The labelled orbit counts have conditioned Poisson weights, and the
difference between the two degree-four counts supplies the Gaussian
fluctuation.
[Configuration law](../Erdos1162/ConfigurationLaw.lean) · [Conditioned limit](../Erdos1162/ConditionedLimit.lean)

## The concentration window

Write $\Phi$ for the standard normal distribution function. Given
$0<\eta<1$, choose $t>0$ so that $\Phi(t)-\Phi(-t)>1-\eta$. The fraction
of configurations with $-t<Z_n\le t$ tends to this difference, by convergence
at the two fixed thresholds.

The saddle equation gives $r_n^4/n\to48$, so $\sigma_n/n\to0$ and
$\mu_n/n\to3/8$. Consequently both $(\mu_n-t\sigma_n)/n$ and
$(\mu_n+t\sigma_n)/n$ tend to $3/8$. For every fixed $\varepsilon>0$, the
whole interval between them eventually lies within $\varepsilon$ of $3/8$.
Letting $\eta$ tend to zero shows that the fraction of configurations in this
window tends to one. [Saddle estimates](../Erdos1162/Saddle.lean) · [Threshold argument](../Erdos1162/OrderConcentration.lean)

Discarding configurations that fail a projection costs $o(M_n)$, so the
embedding gives the stated lower bound for $W_n(\varepsilon)$. In Lean, the
probability transfer applies the same embedding to the concentration event
and its complement using $N_n/M_n\to1$. Equivalently, divide the lower
bound by $N_n$, use $W_n(\varepsilon)\le N_n$, and let $\delta$ tend to zero.
[Conditional concentration transfer](../Erdos1162/OrderConcentration.lean#L118)

Plasma AI proved the order law and the concentration at $3/8$, using Sarid's
critical family and counting asymptotic.
