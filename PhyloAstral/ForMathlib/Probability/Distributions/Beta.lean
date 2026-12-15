module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Euler's integral for the beta function

Mathlib defines the beta function on the reals by the gamma function,
`ProbabilityTheory.beta a b = Γ(a) Γ(b) / Γ(a + b)`. For `a, b > 0` it is Euler's integral
`∫₀¹ t^(a - 1) (1 - t)^(b - 1) dt`, whose integrand is integrable on `[0, 1]`.

* `ProbabilityTheory.intervalIntegrable_rpow_mul_one_sub_rpow`: the integrand is integrable on
  `[0, 1]`;
* `ProbabilityTheory.beta_eq_integral`: `B(a, b) = ∫₀¹ t^(a - 1) (1 - t)^(b - 1) dt`.

Both follow Mathlib's proof of `ProbabilityTheory.lintegral_betaPDF_eq_one`, from the complex beta
integral `Complex.betaIntegral`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- For `a, b > 0`, `t ↦ t^(a - 1) (1 - t)^(b - 1)` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  refine (h.re).congr_fun (fun t ht => ?_) measurableSet_Ioc
  have h0 : 0 ≤ t := ht.1.le
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  simp only
  rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
    show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h0, ← Complex.ofReal_cpow h1, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- **Euler's integral.** For `a, b > 0`, `B(a, b) = ∫₀¹ t^(a - 1) (1 - t)^(b - 1) dt`. -/
theorem beta_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a b = ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  have h := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h0 : 0 ≤ t := ht.1.le
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [RCLike.re_to_complex,
      show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
      show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h0, ← Complex.ofReal_cpow h1, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h

end ProbabilityTheory
