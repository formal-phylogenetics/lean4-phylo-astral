module

public import PhyloAstral.ForMathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The local posterior probability of a branch (Sayyari, Mirarab 2016)

Sayyari and Mirarab (2016) compute the support of an internal branch of a species tree from the
gene trees. Around the branch, a quadripartition `Q` of the species, each gene tree of `n` gives
each quartet of species from the four parts one of three topologies, and `x̄₁`, `x̄₂`, `x̄₃` are the
frequencies of the three topologies averaged over the quartets (eq:fqs), `x̄₁` that of `Q`. They
model `x̄` as multinomial with parameters `θ₁`, `θ₂`, `θ₃`, the two smaller ones equal, and `Q` is
in the species tree exactly when `θ₁ > 1/3`. With the prior on `θⱼ` that a Yule process of rate `λ`
gives (Lemma 2, eq:prior), the posterior probability of `Q` (Lemma 1, eq:pp, eq:lik, eq:marg) has a
closed form (Theorem 1, eq:ppf):

`P(Q | x̄) = h(x̄₁) / (h(x̄₁) + 2^(x̄₂ - x̄₁) h(x̄₂) + 2^(x̄₃ - x̄₁) h(x̄₃))`,
`h(x) = B(x + 1, n - x + 2λ) (1 - I_{1/3}(x + 1, n - x + 2λ))`,

with `B` the beta function and `I` the regularized incomplete beta function.

* `incBetaReg x a b`: `I_x(a, b)`, and `incBetaReg_eq_betaMeasure`: for `a, b > 0` and
  `x ∈ [0, 1]`, the distribution function of the beta law at `x`;
* `localPPh`, `localPP`: `h` and the local posterior probability, eq:ppf;
* `localPP_eq_div`: the same with the factors `2^(x̄ⱼ)` inside, the form of lean4-wastral;
* `multinomialCoeff`, `likelihood`, `prior`, `posterior`: the posterior of `Q` by Lemma 1 with the
  prior of Lemma 2;
* `posterior_eq_localPP`: **Theorem 1**, the posterior is eq:ppf.

The number of gene trees `n` is an argument: when every gene tree has every species,
`x̄₁ + x̄₂ + x̄₃ = n`, which is how lean4-astral-pro and lean4-wastral write it.

## Sources

`incBetaReg` and `incBetaReg_eq_betaMeasure` from lean4-wastral
(`Wastral/BranchSupport/Defs.lean`, in the namespace `Wastral`, where `localPP` has the factors
`2^(x̄ⱼ)` inside `h`); `localPPh` and `localPP` as lean4-astral-pro states them
(`AstralPro/LocalPP.lean`, Definition 8 of Zhang et al. 2020, with the beta function as Euler's
integral, `AstralPro.betaFn`), on Mathlib's `ProbabilityTheory.beta`.
<https://github.com/formal-phylogenetics>.

## References

* E. Sayyari, S. Mirarab, *Fast Coalescent-Based Computation of Local Branch Support from Quartet
  Frequencies*, Mol. Biol. Evol. 33 (2016) 1654–1668, Lemmas 1 and 2 and Theorem 1.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace External.SayyariMirarab2016

/-! ### The regularized incomplete beta function -/

/-- The regularized incomplete beta function
`I_x(a, b) = (1 / B(a, b)) ∫_0^x t^{a-1} (1 - t)^{b-1} dt`. -/
def incBetaReg (x a b : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / ProbabilityTheory.beta a b

/-- For `a, b > 0` and `x ∈ [0, 1]`, `I_x(a, b)` is the distribution function of the beta law
`Beta(a, b)` at `x`. -/
theorem incBetaReg_eq_betaMeasure {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incBetaReg x a b = (ProbabilityTheory.betaMeasure a b (Set.Iic x)).toReal := by
  obtain ⟨hx0, hx1⟩ := hx
  have hB := ProbabilityTheory.beta_pos ha hb
  have hpdf : ∀ t, 0 ≤ ProbabilityTheory.betaPDFReal a b t := by
    intro t
    unfold ProbabilityTheory.betaPDFReal
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h.1.le _))
        (Real.rpow_nonneg (by linarith [h.2]) _)
    · exact le_rfl
  -- the measure of `(-∞, x]` is the integral of the density over it
  have hmeas : (ProbabilityTheory.betaMeasure a b (Set.Iic x)).toReal =
      ∫ t in Set.Iic x, ProbabilityTheory.betaPDFReal a b t := by
    rw [ProbabilityTheory.betaMeasure, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpdf)
        (ProbabilityTheory.measurable_betaPDFReal a b).aestronglyMeasurable]
    rfl
  rw [hmeas, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Set.Ioc_subset_Iic_self (fun t ht => ?_), integral_Ioc_eq_integral_Ioo]
  · unfold incBetaReg
    rw [intervalIntegral.integral_of_le hx0, integral_Ioc_eq_integral_Ioo, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [ProbabilityTheory.betaPDFReal, ht.1, ht.2.trans_le hx1, and_self, ↓reduceIte]
    ring
  · -- the density vanishes on `(-∞, 0]`
    obtain ⟨htx, ht0⟩ := ht
    have : ¬ 0 < t := fun h => ht0 ⟨h, htx⟩
    simp [ProbabilityTheory.betaPDFReal, this]

/-! ### The local posterior probability -/

/-- The function `h(x) = B(x + 1, n - x + 2λ)(1 - I_{1/3}(x + 1, n - x + 2λ))` of Theorem 1, for
`n` gene trees and the rate `λ` of the Yule prior. -/
def localPPh (lam n x : ℝ) : ℝ :=
  ProbabilityTheory.beta (x + 1) (n - x + 2 * lam) *
    (1 - incBetaReg (1 / 3) (x + 1) (n - x + 2 * lam))

/-- **The local posterior probability** (`sayyari2016:eq:ppf`) of a branch with quadripartition
`Q`, for `n` gene trees, the rate `λ = lam` of the Yule prior, and the average frequencies `x₁`
(the topology of `Q`), `x₂`, `x₃` of the three topologies around it:
`h(x₁) / (h(x₁) + 2^(x₂ - x₁) h(x₂) + 2^(x₃ - x₁) h(x₃))`. -/
def localPP (lam n x₁ x₂ x₃ : ℝ) : ℝ :=
  localPPh lam n x₁ /
    (localPPh lam n x₁ + (2 : ℝ) ^ (x₂ - x₁) * localPPh lam n x₂ +
      (2 : ℝ) ^ (x₃ - x₁) * localPPh lam n x₃)

/-- The local posterior probability with the factors `2^(xⱼ)` inside:
`2^x₁ h(x₁) / (2^x₁ h(x₁) + 2^x₂ h(x₂) + 2^x₃ h(x₃))`. -/
theorem localPP_eq_div (lam n x₁ x₂ x₃ : ℝ) :
    localPP lam n x₁ x₂ x₃ =
      (2 : ℝ) ^ x₁ * localPPh lam n x₁ /
        ((2 : ℝ) ^ x₁ * localPPh lam n x₁ + (2 : ℝ) ^ x₂ * localPPh lam n x₂ +
          (2 : ℝ) ^ x₃ * localPPh lam n x₃) := by
  have h1 : (0 : ℝ) < 2 ^ x₁ := Real.rpow_pos_of_pos two_pos x₁
  rw [localPP, Real.rpow_sub two_pos, Real.rpow_sub two_pos, ← mul_div_mul_left _ _ h1.ne']
  congr 1
  field_simp

/-! ### Theorem 1: the posterior probability -/

/-- The coefficient `Γ = Γ(n + 1) / (Γ(x₁ + 1) Γ(x₂ + 1) Γ(x₃ + 1))` of the multinomial likelihood
(`sayyari2016:eq:lik`). -/
def multinomialCoeff (n x₁ x₂ x₃ : ℝ) : ℝ :=
  Real.Gamma (n + 1) / (Real.Gamma (x₁ + 1) * Real.Gamma (x₂ + 1) * Real.Gamma (x₃ + 1))

/-- The likelihood `P(x̄ = (x₁, x₂, x₃) | θⱼ = t) = Γ t^x ((1 - t)/2)^(n - x)`
(`sayyari2016:eq:lik`), for the topology `j` of frequency `x`, the two others of probability
`(1 - t)/2`. -/
def likelihood (n x₁ x₂ x₃ x t : ℝ) : ℝ :=
  multinomialCoeff n x₁ x₂ x₃ * t ^ x * ((1 - t) / 2) ^ (n - x)

/-- The prior density `f_θ(t) = λ (3 (1 - t)/2)^(2λ - 1)` of `θⱼ` on `[1/3, 1]` that a Yule process
of rate `λ` gives (`sayyari2016:lem:prior`, eq:prior). -/
def prior (lam t : ℝ) : ℝ :=
  lam * (3 * (1 - t) / 2) ^ (2 * lam - 1)

/-- The posterior probability `P(θ₁ > 1/3 | x̄)` that the species tree has the topology of the
branch (`sayyari2016:lm:lpp`, eq:pp with the marginal eq:marg): the integral over `[1/3, 1]` of
the likelihood of the first topology against the prior, over the sum of those of the three. -/
def posterior (lam n x₁ x₂ x₃ : ℝ) : ℝ :=
  (∫ t in (1 / 3 : ℝ)..1, likelihood n x₁ x₂ x₃ x₁ t * prior lam t) /
    ((∫ t in (1 / 3 : ℝ)..1, likelihood n x₁ x₂ x₃ x₁ t * prior lam t) +
      (∫ t in (1 / 3 : ℝ)..1, likelihood n x₁ x₂ x₃ x₂ t * prior lam t) +
      (∫ t in (1 / 3 : ℝ)..1, likelihood n x₁ x₂ x₃ x₃ t * prior lam t))

/-- The integral of the likelihood of a topology of frequency `x` against the prior, over
`[1/3, 1]`: `Γ λ (3/2)^(2λ - 1) 2^(-n) 2^x h(x)`. -/
theorem integral_likelihood_mul_prior {lam n x₁ x₂ x₃ x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    (hxn : x ≤ n) :
    ∫ t in (1 / 3 : ℝ)..1, likelihood n x₁ x₂ x₃ x t * prior lam t =
      multinomialCoeff n x₁ x₂ x₃ * lam * (3 / 2 : ℝ) ^ (2 * lam - 1) / (2 : ℝ) ^ n *
        ((2 : ℝ) ^ x * localPPh lam n x) := by
  set a := x + 1
  set b := n - x + 2 * lam
  have ha : 0 < a := by positivity
  have hb : 0 < b := by simp only [b]; linarith
  set g : ℝ → ℝ := fun t => t ^ (a - 1) * (1 - t) ^ (b - 1)
  have hg := ProbabilityTheory.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have hB := ProbabilityTheory.beta_pos ha hb
  -- on `(1/3, 1)` the integrand is a constant times `g`
  have hpt : ∀ t ∈ Set.Ioo (1 / 3 : ℝ) 1, likelihood n x₁ x₂ x₃ x t * prior lam t =
      multinomialCoeff n x₁ x₂ x₃ * lam * (3 / 2 : ℝ) ^ (2 * lam - 1) / (2 : ℝ) ^ n *
        (2 : ℝ) ^ x * g t := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : (2 : ℝ) ^ (n - x) = 2 ^ n / 2 ^ x := Real.rpow_sub two_pos n x
    have h3 : (1 - t) ^ (n - x) * (1 - t) ^ (2 * lam - 1) = (1 - t) ^ (b - 1) := by
      rw [← Real.rpow_add h1]
      congr 1
      simp only [b]
      ring
    have hpos : (0 : ℝ) < 2 ^ x := Real.rpow_pos_of_pos two_pos x
    have hpos' : (0 : ℝ) < 2 ^ n := Real.rpow_pos_of_pos two_pos n
    simp only [likelihood, prior, g, a]
    rw [Real.div_rpow h1.le zero_le_two, h2,
      show 3 * (1 - t) / 2 = 3 / 2 * (1 - t) by ring,
      Real.mul_rpow (by norm_num) h1.le, add_sub_cancel_right, ← h3]
    field_simp
  -- `∫_{1/3}^1 g = B(a, b) - ∫_0^{1/3} g = B(a, b)(1 - I_{1/3}(a, b))`
  have hsplit : ∫ t in (1 / 3 : ℝ)..1, g t = ProbabilityTheory.beta a b *
      (1 - incBetaReg (1 / 3) a b) := by
    have h03 : IntervalIntegrable g volume 0 (1 / 3) :=
      hg.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (by norm_num))
    rw [← intervalIntegral.integral_interval_sub_left hg h03,
      ← ProbabilityTheory.beta_eq_integral ha hb, incBetaReg, mul_sub, mul_one,
      mul_div_cancel₀ _ hB.ne']
  calc ∫ t in (1 / 3 : ℝ)..1, likelihood n x₁ x₂ x₃ x t * prior lam t
      = ∫ t in (1 / 3 : ℝ)..1, multinomialCoeff n x₁ x₂ x₃ * lam * (3 / 2 : ℝ) ^ (2 * lam - 1) /
          (2 : ℝ) ^ n * (2 : ℝ) ^ x * g t := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hpt
    _ = multinomialCoeff n x₁ x₂ x₃ * lam * (3 / 2 : ℝ) ^ (2 * lam - 1) / (2 : ℝ) ^ n *
          ((2 : ℝ) ^ x * localPPh lam n x) := by
        rw [intervalIntegral.integral_const_mul, hsplit, localPPh]
        ring

/-- **Theorem 1** (`sayyari2016:thm:pp`). For `n` gene trees, the Yule prior of rate `λ > 0` and
frequencies `0 ≤ xⱼ ≤ n`, the posterior probability of the topology of the branch, by Lemma 1 with
the prior of Lemma 2, is the local posterior probability
`h(x₁) / (h(x₁) + 2^(x₂ - x₁) h(x₂) + 2^(x₃ - x₁) h(x₃))`. -/
theorem posterior_eq_localPP {lam n x₁ x₂ x₃ : ℝ} (hlam : 0 < lam) (h₁ : 0 ≤ x₁) (h₁' : x₁ ≤ n)
    (h₂ : 0 ≤ x₂) (h₂' : x₂ ≤ n) (h₃ : 0 ≤ x₃) (h₃' : x₃ ≤ n) :
    posterior lam n x₁ x₂ x₃ = localPP lam n x₁ x₂ x₃ := by
  have hK : 0 < multinomialCoeff n x₁ x₂ x₃ * lam * (3 / 2 : ℝ) ^ (2 * lam - 1) / (2 : ℝ) ^ n := by
    have hn : 0 < n + 1 := by linarith
    unfold multinomialCoeff
    have := Real.Gamma_pos_of_pos hn
    have := Real.Gamma_pos_of_pos (by linarith : 0 < x₁ + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < x₂ + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < x₃ + 1)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (2 * lam - 1)
    have := Real.rpow_pos_of_pos two_pos n
    positivity
  rw [posterior, integral_likelihood_mul_prior hlam h₁ h₁',
    integral_likelihood_mul_prior hlam h₂ h₂', integral_likelihood_mul_prior hlam h₃ h₃',
    ← mul_add, ← mul_add, mul_div_mul_left _ _ hK.ne', localPP_eq_div]

end External.SayyariMirarab2016
