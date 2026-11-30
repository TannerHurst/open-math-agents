import Mathlib

/-!
# Prime ideals being finitely-generated implies coherence?

Source: https://mathoverflow.net/questions/312186
Credit: @TannerHurst

Let `R` be a non-noetherian local domain such that

* (*) every prime ideal `P` of `R` with `ht(P) < ∞` is finitely generated, and
* (**) every finitely generated (proper) ideal `I` of `R` has `ht(I) < ∞`.

Question: is `R` necessarily coherent, that is, is the intersection `I ∩ J` of any two
finitely generated ideals `I` and `J` of `R` again finitely generated?

The statement below claims that the answer is yes.

Notes on the translation.

* Heights are Mathlib's `Ideal.height`, valued in `ℕ∞`. For a prime ideal it is the usual
  height of the prime; for a general ideal it is the least height of a prime containing it.
* In (**) the ideal is required to be proper (`I ≠ ⊤`). Mathlib gives the unit ideal height
  `⊤` (`Ideal.height_top`), so read literally (**) would fail for `I = R`, which is finitely
  generated. The hypotheses would then be contradictory and the statement vacuous, so the
  unit ideal is excluded, as the question intends.
* The conclusion is the asker's own gloss of coherence. For a domain it is equivalent to
  coherence (every finitely generated ideal is finitely presented) by Chase's criterion,
  since the annihilator of an element is `0` or `R`.
* The hypotheses can hold in a non-noetherian ring: the localization of `k[x₁, x₂, …]` at
  `(x₁, x₂, …)` satisfies them. That ring is coherent, so it is not a counterexample.
-/

namespace OMA.S_mo_312186

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R],
    ¬ IsNoetherianRing R →
    (∀ P : Ideal R, P.IsPrime → P.height < ⊤ → P.FG) →
    (∀ I : Ideal R, I.FG → I ≠ ⊤ → I.height < ⊤) →
    ∀ I J : Ideal R, I.FG → J.FG → (I ⊓ J).FG := by
  sorry

end OMA.S_mo_312186
