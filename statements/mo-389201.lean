import Mathlib

/-!
# Reversed Bernstein inequality

Source: https://mathoverflow.net/questions/389201
Credit: @TannerHurst

Let `𝕋 = ℝ/ℤ` and let `f ∈ L¹(𝕋)` have vanishing Fourier coefficients `f̂(j) = 0` for all
`|j| < n`. Is it true that for all `1 ≤ p ≤ ∞` there is a constant `C`, independent of `n`, `p`
and `f`, with `‖f'‖_p ≥ C n ‖f‖_p`?

The statement below claims that the answer is yes.

Notes on the translation.

* Functions on `𝕋` are `1`-periodic functions `f : ℝ → ℂ`, and `‖·‖_p` is the `L^p` norm on one
  period, `eLpNorm` for Lebesgue measure on `(0, 1]`.
* The `j`-th Fourier coefficient is `∫₀¹ f(x) e^{-2πijx} dx`.
* `f` is taken continuously differentiable and `f'` is its classical derivative. For general `f`
  with a distributional derivative the inequality follows by mollification, which keeps the
  vanishing of the low Fourier coefficients.
* The constant `C > 0` is chosen before `n`, `p` and `f`, as asked. The case `n = 0` is allowed;
  there the inequality is trivial.

Why the answer should be yes (not part of the statement). Fix a smooth odd function `m` on `ℝ`
with `m(ξ) = 1/(2πiξ)` for `|ξ| ≥ 1`, and let `φ` be its inverse Fourier transform. Writing
`m = (1 - χ)/(2πiξ)` with `χ` a Schwartz bump equal to `1` near `0` gives `φ(x) = ∫_{y > x} χ̌(y) dy`
for `x > 0` (and symmetrically for `x < 0`), so `φ ∈ L¹(ℝ)`. The periodization `K_n` of `φ(n·)`
satisfies `‖K_n‖_{L¹(𝕋)} ≤ ‖φ‖₁/n` and, by Poisson summation, `K̂_n(j) = 1/(2πij)` for `|j| ≥ n`.
Hence `f = K_n * f'`, and Young's inequality gives `‖f‖_p ≤ (‖φ‖₁/n) ‖f'‖_p` for every `p`, so
`C = 1/‖φ‖₁` works.
-/

namespace OMA.S_mo_389201

open MeasureTheory Complex

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : ENNReal), 1 ≤ p → ∀ f : ℝ → ℂ,
    ContDiff ℝ 1 f → Function.Periodic f 1 →
    (∀ j : ℤ, |j| < n →
      ∫ x in (0 : ℝ)..1, f x * exp (-(2 * Real.pi * I * j * x)) = 0) →
    ENNReal.ofReal (C * n) * eLpNorm f p (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
      eLpNorm (deriv f) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_389201
