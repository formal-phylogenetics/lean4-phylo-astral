# Sayyari, Mirarab 2016

E. Sayyari, S. Mirarab, *Fast coalescent-based computation of local branch support from quartet
frequencies*, Mol. Biol. Evol. 33 (2016) 1654-1668,
[doi:10.1093/molbev/msw079](https://doi.org/10.1093/molbev/msw079).

## The statements

| Source | Lean | Status |
| --- | --- | --- |
| The regularized incomplete beta function `I_x(a, b)`, and the distribution function of the beta law | [`External.SayyariMirarab2016.incBetaReg`](LocalPP.lean#L60), [`incBetaReg_eq_betaMeasure`](LocalPP.lean#L65) | proved |
| Theorem 1, eq. (ppf): the local posterior probability `h(x̄₁) / (h(x̄₁) + 2^(x̄₂ - x̄₁) h(x̄₂) + 2^(x̄₃ - x̄₁) h(x̄₃))`, with `h(x) = B(x + 1, n - x + 2λ)(1 - I_{1/3}(x + 1, n - x + 2λ))` | [`External.SayyariMirarab2016.localPP`](LocalPP.lean#L108), [`localPPh`](LocalPP.lean#L100), and [`localPP_eq_div`](LocalPP.lean#L115), the factors `2^(x̄ⱼ)` inside | definitions |
| Lemma 1, eqs. (pp), (lik), (marg): the posterior of the topology of the branch under the multinomial model of the quartet frequencies; Lemma 2, eq. (prior): the prior that a Yule process of rate `λ` gives | [`External.SayyariMirarab2016.posterior`](LocalPP.lean#L146), [`likelihood`](LocalPP.lean#L135), [`prior`](LocalPP.lean#L140), [`multinomialCoeff`](LocalPP.lean#L129) | definitions |
| Theorem 1: with the prior of Lemma 2, the posterior of Lemma 1 is eq. (ppf) | [`External.SayyariMirarab2016.posterior_eq_localPP`](LocalPP.lean#L211) | proved |

## How the collection uses it

ASTRAL-Pro (Zhang et al. 2020, Definition 8) and wASTRAL (Zhang, Mirarab 2022, "Branch Support")
compute the support of a branch by this formula from their own quartet frequencies, with `n` the sum
`x̄₁ + x̄₂ + x̄₃`. ASTRAL-Pro writes the beta function as Euler's integral, which is Mathlib's
`ProbabilityTheory.beta` for positive arguments
([`ProbabilityTheory.beta_eq_integral`](../../ForMathlib/Probability/Distributions/Beta.lean#L43));
wASTRAL puts the factors `2^(x̄ⱼ)` inside `h`, the form of `localPP_eq_div`.

## The proof

The source's argument (its proof sketch and supplementary material): on `[1/3, 1]` the likelihood
times the prior is `Γ λ (3/2)^(2λ - 1) 2^(-n) 2^(x̄ⱼ) t^(x̄ⱼ) (1 - t)^(n - x̄ⱼ + 2λ - 1)`, whose
integral over `[1/3, 1]` is Euler's integral `B(x̄ⱼ + 1, n - x̄ⱼ + 2λ)` minus its part over
`[0, 1/3]`, `B · I_{1/3}`
([`integral_likelihood_mul_prior`](LocalPP.lean#L154)). The common factor cancels in the ratio, and
dividing by `2^(x̄₁)` gives eq. (ppf). The modeling steps of Lemmas 1 and 2 (the multinomial model,
the absence of anomaly zones for unrooted quartets, the Yule prior on coalescent lengths) are the
source's definitions here, not theorems.
