import Mathlib

/-!
# Is the set of norming vectors of a bounded linear operator weakly closed?

Source: https://mathoverflow.net/questions/303340
Credit: @TannerHurst

Let `H` be a separable Hilbert space, let `p ≥ 2`, and let `T : H → L^p(ℝ^d)` be a bounded
linear operator. Let `M = {f ∈ H : ‖T f‖_{L^p} = ‖T‖ ‖f‖_H}` be the set of norming vectors, the
vectors on which `T` attains its operator norm `‖T‖ = sup {‖T f‖ : ‖f‖ = 1}`.

Question: is `M` closed in the weak topology of `H`? (It is always norm closed.)

The statement below claims that the answer is yes.

Notes on the translation.

* Scalars are real, as in the asker's example (the identity `H¹(ℝ) → L^∞(ℝ)`, whose norming
  vectors are the multiples `a e^{-|x-y|}` with `a, y` real).
* `p` is a real exponent with `2 ≤ p < ∞`, the literal reading of `p ≥ 2`. The endpoint
  `p = ∞` of the asker's motivating example is excluded because there the answer is no: on
  `H = ℓ²` with orthonormal basis `e₀, e₁, …`, put `vₖ = (e₀ + eₖ)/√2` and
  `T x = ∑ₖ ⟨x, vₖ⟩ 1_{[k, k+1)}` in `L^∞(ℝ)`. Then `‖T x‖_∞ = supₖ |⟨x, vₖ⟩|` and
  `‖T‖ = 1`, every `vₖ` is a norming vector, `vₖ` converges weakly to `e₀/√2`, and
  `‖T (e₀/√2)‖_∞ = 1/2 < 1/√2`. For `p = 2` the answer is yes, since `M` is then an eigenspace
  of `T* T`. So the substance of the question is the range `2 < p < ∞`.
* The instance `Fact (1 ≤ p)` only makes `Lp` a normed space and follows from `2 ≤ p`.
* `L^p(ℝ^d)` is `MeasureTheory.Lp ℝ p volume` on `EuclideanSpace ℝ (Fin d)` (Lebesgue measure).
* `‖T‖` is the operator norm of the continuous linear map `T`.
* The weak topology of `H` is Mathlib's `WeakSpace ℝ H`, and `toWeakSpace ℝ H` is the identity
  map from `H` to it. So the conclusion says that the set of norming vectors is closed for the
  weak topology.
-/

namespace OMA.S_mo_303340

open MeasureTheory

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (p : ENNReal) [Fact (1 ≤ p)], 2 ≤ p → p ≠ ⊤ →
    ∀ (d : ℕ) (T : H →L[ℝ] Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    IsClosed (toWeakSpace ℝ H '' {f : H | ‖T f‖ = ‖T‖ * ‖f‖}) := by
  sorry

end OMA.S_mo_303340
