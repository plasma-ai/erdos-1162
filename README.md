# Erdős Problem 1162: counts and orders of subgroups of the symmetric group

This Lean 4 project concerns [Erdős Problem 1162](https://www.erdosproblems.com/1162), as cataloged by Thomas F. Bloom. Erdős and Turán asked for an asymptotic formula for the number of subgroups of the symmetric group `S_n`, and whether there is a statistical theorem about their orders. The project follows [erdosproblems.ai](https://erdosproblems.ai/wiki/problems/group_theory/E1162), Plasma AI's wiki, in reading the second question as asking for a limit law for the order of a uniformly chosen subgroup. Every subgroup of `S_n` acting on the numbered points `1, …, n` counts once, so conjugate subgroups count separately. Write `R = ⌊n/2⌋`, let `ε` be the parity of `n`, and let `G_R` be the number of subspaces of the binary vector space of dimension `R`. We use `M_n` for Amir Sarid's leading term `L_n`.

```
M_n = n! G_R [y^R] (1 + y/6)^ε exp(y/2 + y²/6 + y⁴/384)
```

Lean proves the relative count limit and the Gaussian order law for a uniformly chosen subgroup:

```
#{H ≤ S_n} / M_n → 1,

(log₂ |H| − μ_n) / σ_n → N(0, 1) in distribution, for H uniform among the subgroups of S_n.
```

For `n ≥ 2`, let `r = r_n` be the unique positive root of `R = r/2 + r²/3 + r⁴/96`. The center is `μ_n = 3R/4 + r²/24 − r/8`, and the scale is `σ_n = r/√24`. The Lean statements allow arbitrary values for `r_n` at `n = 0, 1`, which have no effect on the limits. At every real threshold `t`, the proportion of subgroups with standardized log order `(log₂ |H| − μ_n) / σ_n` at or below `t` tends to the standard normal CDF `Φ(t)`. In particular, `log₂ |H| / n` tends to `3/8` in probability.

The Lean count theorem gives the limit without a rate or closed-form approximations for `M_n`. Sarid's manuscript gives written arguments for the stronger formula `L_n (1 + O(2^(-cn)))` and for saddle-point and elementary approximations. `Challenge.lean` states seven theorems with only Mathlib imports. `Solution.lean` proves them, and Comparator checks the proofs against `Challenge.lean`.

Plasma AI found the proof of the order law with AI agents using the models GPT-6.2 Sol, Qwen4 Max, and Claude Opus 5.5, and wrote the Lean formalization with AI agents. The counting argument is Sarid's, as credited below. Plasma AI has reviewed the proof internally. `formalization.yaml` records the models and tools used in each phase.

This formalization has been [registered in Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000037).

## The argument

**Lower bound and the order law.** Marquardt's earlier critical orbit model and Sarid's critical family use `C₂` on two points, the regular Klein four-group and the dihedral group of order eight on four points, and the extraspecial group of order 32 on eight points. Sarid's family uses one fixed point or one natural `S₃` orbit when `n` is odd. The Lean proof counts exactly `M_n` labeled configurations of orbit layouts and binary subspaces. All but a vanishing fraction give distinct subgroups of the prescribed orders. The configuration law samples the four even orbit multiplicities as independent Poisson variables, adds an independent Bernoulli choice of the marker in odd degree, and conditions on the total degree. The difference of the two degree-four orbit counts gives the Gaussian fluctuation of `log₂ |H|`, which persists after conditioning. This gives the three lower bounds of `Challenge.lean` without an upper count.

**Upper bound.** Following Sarid, the upper bound deletes an orbit, or a specified collection of orbits, and bounds the number of ways to restore the deleted parts. For a prescribed action on specified labels, the number of subgroups is exactly the sum, over the subgroups of the remaining points, of their numbers of quotient maps. Sufficiently large transitive orbits are removed by an unconditional forward estimate, using an order bound for primitive groups outside the natural alternating and symmetric groups and comparisons with smaller block actions. Below a common orbit cutoff, the proof bounds the binary and nonbinary families in both parities. It reduces the coarse count to a fixed list of transitive 2-groups and proves the resulting bound, which gives an upper exponent `(1/16 + δ) n²` for every `δ > 0`. The noncritical subgroups then have vanishing relative count, so the number of subgroups divided by `M_n` tends to one.

**Transfer.** Once the count is asymptotic to `M_n`, the canonical family has relative density one among all subgroups, so the Gaussian law and the concentration at `3/8` transfer from the configurations to a uniformly chosen subgroup.

## Literature and scope

The problem is Erdős and Turán's. It is entry 5.73 of *Some of Paul's favorite problems*, the booklet for the 1999 Budapest conference *Paul Erdős and his mathematics*. Pyber proved that the logarithm of the number of subgroups of `S_n` has order `n²`. Roney-Dougal and Tracey proved that its base-two logarithm is `(1/16 + o(1)) n²`. Their Theorem 6 also gives a lower bound on the order of the Sylow 2-subgroup with probability tending to one. [Bloom's booklet citation](https://www.erdosproblems.com/bibs/Va99) · [Pyber, *Asymptotic results for permutation groups*](https://doi.org/10.1090/dimacs/011/14) · [Roney-Dougal and Tracey, Theorems 1 and 6](https://arxiv.org/html/2503.05416v1#S1)

Max Marquardt's working notes at the September 23, 2026 revision identify the four critical even orbit actions and their generating function `exp(x²/2 + x⁴/6 + x⁸/384)`. They analyze the fixed-point and distinguished-triple extensions in odd degree and record candidate counts for both parities under unproved typicality premises. With `y = x²`, the odd placement factors give `1 + y/6`, and those counts are exactly the benchmark `M_n` above. For the restricted even-degree model, the notes use the same saddle equation and a Gaussian conditioning heuristic to predict the centering correction `r²/24 − r/8`, leading variance `r²/24` and fluctuation scale `n^(1/4)`. Conjecture 9.3(ii) predicts concentration at `3/8` for a uniformly chosen subgroup of `S_n`. [Critical orbit model](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L389) · [Order heuristic and odd extensions](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L460-L473) · [Conjecture and benchmarks](https://github.com/incrediblecrab/armchair-mathematics/blob/5ac76da237c3309e3a6ad9422406ad7622e2148b/NOTES.md#L475-L503)

Amir Sarid's unrefereed 2026 manuscript *Precise asymptotics for subgroups of the symmetric group: The critical model, section capacity, and global reduction* gives the written argument for the exponential relative error with leading term `L_n`, together with saddle-point and elementary approximations. The counting asymptotic is Sarid's, and the counting proof follows his critical family, lower-bound construction, orbit-deletion method and boundedness induction. Plasma AI proved the Gaussian order law for a uniformly chosen subgroup. Marquardt's heuristic for a restricted even-degree model predicted the same centering correction and leading variance. Plasma AI wrote the Lean proof, which in places follows the statements and names of Sarid's Lean lemmas. The counting claim was submitted to Bloom's site on October 1, 2026. [Pinned manuscript](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf) · [Direct proof claim](https://www.erdosproblems.com/forum/thread/1162/proof-claims#proof-claim-381)

Sarid's pinned Lean 4.30.0 source gives a proof term for the exponential-error endpoint under seven named hypotheses. The upstream README also describes a six-parameter route with classification inputs. Here, `Erdos1162/UpstreamBenchmark.lean` identifies `M_n` with the finite rational expression for `L_n`, and the relative count limit is proved in Lean with Mathlib as the sole mathematical library. Unlike the upstream endpoint, the relative count limit takes no additional hypotheses. Its Lean proof uses Mathlib alone, which does not contain the classification of finite simple groups, so it does not depend on that classification. [Pinned seven-input endpoint](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/formal/SymmetricSubgroupAsymptotics/MarkedC4PublishedSevenTargets.lean#L14-L35) · [Pinned upstream README](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/formal/README.md)

Patrick White and Claude's August 11, 2026 working report gives exact counts by order and a discrete theta order law within the family of `p`-subgroups whose nontrivial orbits all have size `p`. [Erdős Problem a Day report](https://www.erdosproblemaday.com/day/1162-order-refined-p-orbit-slice)

To our knowledge, the proof of the Gaussian CDF limit with the stated normalization for a uniformly chosen subgroup of `S_n` is new. The claim reflects a targeted search on November 25, 2026 of Bloom's problem entry, discussion and proof claims, Formal Conjectures, arXiv, and the public web. The search found the restricted laws and heuristic above. [Problem entry](https://www.erdosproblems.com/1162) · [Discussion](https://www.erdosproblems.com/forum/discuss/1162) · [Proof claims](https://www.erdosproblems.com/forum/thread/1162/proof-claims)

The earlier Formal Conjectures entry defines `Erdos1162.f` to count the same subgroups. Its `erdos_1162.answer` leaves the formula unspecified and the file states only the counting question. This development defines its statements independently. [Pinned Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/a02e7e522c5b06d487a9038b74ad0712e67ba674/FormalConjectures/ErdosProblems/1162.lean)

Outside the comparison, `IdealLocalLimit.lean` proves a uniform Gaussian local limit for the binary exponent in the ideal configuration model conditioned on degree and a specified marker. The marker is the fixed-point choice in odd degree or the unmarked choice in even degree, with odd part 1, or the triple choice in odd degree, with odd part 3. `ConfigurationLocalLimit.lean` identifies the configuration atom probabilities and bounds the marker probabilities from below. `LocalOrderTransfer.lean` proves the local limit for uniformly chosen actual subgroups conditioned on either admissible odd part, assuming an exponential relative count bound.

## Publication layout

`Challenge.lean` states the results using only Mathlib imports. Its seven `sorry` proofs are deliberate: this file contains the statements to audit.

- `subgroupCountBenchmark n` is `M_n`, with `G_R` written as the number of submodules of `Fin R → ZMod 2` and the coefficient extracted from Mathlib's power series.
- `SubgroupCountingAsymptotic` says that the number of subgroups of `Equiv.Perm (Fin n)` divided by `M_n` tends to one.
- `fraction n P` is the proportion of subgroups of `Equiv.Perm (Fin n)` that satisfy `P`, each subgroup counted once.
- `center n r` is `μ_n` written in terms of `r`.

`Solution.lean` imports the proof development and supplies the seven theorems. `comparator.json` selects their names and the allowed axioms for [Comparator](https://github.com/leanprover/comparator).

- `subgroup_count_asymptotic`, the counting asymptotic.
- `subgroup_order_gaussian`, the Gaussian CDF limit for every positive sequence `r` satisfying the saddle-point equation for `n ≥ 2`.
- `subgroup_count_benchmark_lower`, `subgroup_order_count_lower` and `subgroup_order_concentration_count_lower`, lower bounds for the number of subgroups, those at or below a standardized logarithmic threshold, and those with `|log₂ |H| / n − 3/8| < ε`. These bounds require no upper count.
- `subgroup_order_gaussian_of_counting_asymptotic` and `subgroup_order_concentration_of_counting_asymptotic`, the order law and the concentration at `3/8` derived from the counting asymptotic.

`subgroup_count_asymptotic` discharges the hypothesis of the two conditional forms.

The proof development lives under `Erdos1162/`:

- `Statement.lean` repeats the definitions of `Challenge.lean`.
- `ProfileSeries.lean` and `SubspaceProduct.lean` count the labeled critical orbit profiles and the binary subspaces, and `CountingFormula.lean` proves that `M_n` counts the labeled configurations exactly.
- `ConfigurationEmbedding.lean` and `ConfigurationValidity.lean` build the canonical subgroups and bound the configurations that fail to project onto every block. `Saddle.lean`, `ConditionedLimit.lean` and `ConfigurationLaw.lean` prove the Gaussian law for configurations, and `CountTransfer.lean` transfers order events from configurations to subgroups.
- `OrbitDeletion.lean` and `FixedPointDeletion.lean` prove the exact deletion counts. `LargeTransitiveOrbitCount.lean` removes the sufficiently large transitive orbits, with the primitive order bounds in `Babai*.lean`, `BochertMotion.lean` and `PyberSplitting.lean`. `BinaryFixedWordNormalF32.lean` proves the coarse count, and `NativeBoundedCounting.lean` reduces the bounded-width count to three polynomial forward estimates and handles the other rows. `NativeSharpCounting.lean` discharges those estimates and proves the relative count limit.
- `OrderConcentration.lean` proves the concentration at `3/8`.
- `FinalAssembly.lean` assembles the main proofs and imports the concentration results. `Solution.lean` exposes the seven compared theorem names.

The other modules include case-by-case orbit estimates. Results outside the compared proof include the local limit (`PoissonLocalLimit.lean`, `IdealLocalLimit.lean`, `LocalOrderTransfer.lean`), the comparison with Sarid's specification (`UpstreamBenchmark.lean`), the probability bound for small orders (`SmallOrder.lean`), and further estimates.

`scripts/StatementCheck.lean` checks saddle-point existence for `n ≥ 2`, positivity of `M_n`, and `M_3 = 8`. It also guards the axioms of the compared theorems and intermediate results. Run it on a built library with `lake env lean scripts/StatementCheck.lean`.

The [blueprint](blueprint/subgroup_count_and_order.md) explains the checked count and CDF limits. `blueprint/order_law.md` explains the limit at `3/8`. `blueprint/orbit_estimates.md` and `blueprint/affine_orbits.md` document written estimates and their external inputs. The Lean development is the proof of record. The Lean primitive-order bounds use arguments of Babai and Pyber and a weaker form of Bochert's minimal-degree bound. The written orbit notes also cite external generator, permutation group and simple group bounds, and invoke the odd-order theorem. See the theorem-level citations there and in `formalization.yaml`.

Every Lean file uses the module system and begins with `module`. Most library files expose their definitions with `@[expose] public section`, and the rest open a plain `public section`. Files use `public import` for re-exports and plain `import` for other imports. Mathlib is the sole mathematical dependency. No file imports all of Mathlib. Finite checks use `decide +kernel` and the development uses no `native_decide`. Some files use `import all`, which makes the private declarations of the imported module visible.

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/` also holds the checks of the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate), unchanged: `check-lean-sources.py` checks the module headers and the 10,000-line limit, `validate-formalization.rb` checks `formalization.yaml`, and `verify-comparator.sh` runs the toolchain's `lake comparator` with its bundled NanoDa and con-ron kernels (it needs Linux and `bwrap`). Palomar registers only NanoDa with `lake comparator` and replays con-ron afterwards as a separate, advisory check.

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its intentional `sorry` warnings. The proofs in `Solution` can also be built directly with `lake build Solution`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-1162,
  author = {{Plasma AI}},
  title = {{Erdős Problem 1162: counts and orders of subgroups of the symmetric group}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-1162}},
  year = {2026}
}
```
