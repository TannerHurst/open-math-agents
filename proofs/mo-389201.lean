import OMAStatements.S_mo_389201
import Mathlib

-- Problem: mo-389201, a reversed Bernstein inequality (https://mathoverflow.net/questions/389201)
-- Credit: @TannerHurst

/-!
# A reversed Bernstein inequality on the circle

If `f : ℝ → ℂ` is `C¹`, `1`-periodic and its Fourier coefficients vanish for `|j| < n`, then
`n / (24 π) * ‖f‖_p ≤ ‖f'‖_p` for every `p ∈ [1, ∞]`. So the constant is `C = 1 / (24 π)`.

Method: a Jackson-type kernel; no Fourier transform on the line is needed.

1. Kernel. Let `m = (n + 1) / 2` and `D(y) = ∑_{k < m} e^{2πiky}`. Then `|D|⁴` is a trigonometric
   polynomial whose frequencies `a - b + c - d` satisfy `|a - b + c - d| ≤ 2m - 2 < n`, so every
   translate of `f` is orthogonal to it over a period. With `Z = ∫_{-1/2}^{1/2} |D|⁴` and
   `ρ = |D|⁴ / Z` this gives `f(x) = ∫ ρ(y) (f(x) - f(x - y)) dy`.
2. Bounds. `|D| ≤ m` and `|D(y)| · 2|y| ≤ 1` for `|y| ≤ 1/2` (from `|e^{2πiy} - 1| ≥ 4|y|`), hence
   `|D|⁴ ≤ 2m⁴ / (1 + 16 m⁴ y⁴)`, whose first moment is `(m² / 2) arctan (m²) ≤ π m² / 4`.
   Since `Re D ≥ m / 2` for `|y| ≤ 1 / (6m)`, `Z ≥ m³ / 48`. So `∫ ρ(y) |y| dy ≤ 12π / m ≤ 24π / n`.
3. `f(x) - f(x - y) = ∫_0^1 y f'(x - y + t y) dt` (fundamental theorem of calculus).
4. An integral form of Minkowski's inequality, proved here from Hölder's inequality and Tonelli,
   together with the translation invariance of `∫_0^1 |g|^p` for periodic `g`, turns the pointwise
   bound `|f(x)| ≤ ∫∫ ρ(y) |y| |f'(x - y + t y)| dt dy` into `‖f‖_p ≤ (24π / n) ‖f'‖_p`.
   For `p = ∞` the bound is used pointwise, with `|f'| ≤ ‖f'‖_∞` everywhere by continuity.
-/

open MeasureTheory Complex Real intervalIntegral
open scoped ENNReal

namespace MO389201


/-- `D m y = ∑_{k<m} e^{2πiky}`. -/
noncomputable def D (m : ℕ) (y : ℝ) : ℂ :=
  ∑ k ∈ Finset.range m, Complex.exp (2 * π * I * k * y)

lemma exp_two_pi_I_mul (t : ℝ) : Complex.exp (2 * π * I * t) = Complex.exp (I * ((2 * π * t : ℝ) : ℂ)) := by
  congr 1; push_cast; ring

lemma norm_exp_two_pi_I (t : ℝ) : ‖Complex.exp (2 * π * I * t)‖ = 1 := by
  rw [show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_D_le (m : ℕ) (y : ℝ) : ‖D m y‖ ≤ m := by
  unfold D
  calc ‖∑ k ∈ Finset.range m, Complex.exp (2 * π * I * k * y)‖
      ≤ ∑ k ∈ Finset.range m, ‖Complex.exp (2 * π * I * k * y)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range m, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have := norm_exp_two_pi_I ((k : ℝ) * y)
        rw [← this]; congr 2; push_cast; ring
    _ = m := by simp

lemma D_mul (m : ℕ) (y : ℝ) :
    D m y * (Complex.exp (2 * π * I * y) - 1) = Complex.exp (2 * π * I * y) ^ m - 1 := by
  unfold D
  have : ∀ k : ℕ, Complex.exp (2 * π * I * k * y) = Complex.exp (2 * π * I * y) ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [this]
  exact geom_sum_mul _ _

lemma four_abs_le_norm_exp_sub_one {y : ℝ} (hy : |y| ≤ 1 / 2) :
    4 * |y| ≤ ‖Complex.exp (2 * π * I * y) - 1‖ := by
  rw [exp_two_pi_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h2 : (2 * π * y) / 2 = π * y := by ring
  rw [h2, abs_two]
  have hpi : 0 < π := Real.pi_pos
  have key : 2 * |y| ≤ |Real.sin (π * y)| := by
    have h0 : 0 ≤ π * |y| := by positivity
    have h1 : π * |y| ≤ π / 2 := by nlinarith [abs_nonneg y]
    have := Real.mul_le_sin h0 h1
    have e : 2 / π * (π * |y|) = 2 * |y| := by field_simp
    rw [e] at this
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at this ⊢
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at this
      rw [abs_of_nonpos h]
      calc 2 * -y ≤ Real.sin (π * -y) := this
        _ = - Real.sin (π * y) := by rw [mul_neg, Real.sin_neg]
        _ ≤ |Real.sin (π * y)| := neg_le_abs _
  linarith

lemma norm_D_mul_two_abs_le (m : ℕ) {y : ℝ} (hy : |y| ≤ 1 / 2) : ‖D m y‖ * (2 * |y|) ≤ 1 := by
  have h1 := four_abs_le_norm_exp_sub_one hy
  have h2 : ‖D m y‖ * ‖Complex.exp (2 * π * I * y) - 1‖ ≤ 2 := by
    rw [← norm_mul, D_mul]
    calc ‖Complex.exp (2 * π * I * y) ^ m - 1‖ ≤ ‖Complex.exp (2 * π * I * y) ^ m‖ + ‖(1:ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_exp_two_pi_I]; norm_num
  have h3 : ‖D m y‖ * (4 * |y|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans h2
  nlinarith [norm_nonneg (D m y), abs_nonneg y]

lemma half_le_re_D (m : ℕ) {y : ℝ} (hy : |y| ≤ 1 / (6 * m)) : (m : ℝ) / 2 ≤ (D m y).re := by
  unfold D
  rw [Complex.re_sum]
  have : ∀ k ∈ Finset.range m, (1 / 2 : ℝ) ≤ (Complex.exp (2 * π * I * k * y)).re := by
    intro k hk
    have hk' : (k : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hk
    rw [show (2 * π * I * k * y : ℂ) = ((2 * π * k * y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    have hm : (0 : ℝ) < m := lt_of_le_of_lt (Nat.cast_nonneg k) hk'
    have hb : |2 * π * k * y| ≤ π / 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * π * k)]
      calc 2 * π * k * |y| ≤ 2 * π * m * (1 / (6 * m)) := by
            apply mul_le_mul (by nlinarith [Real.pi_pos]) hy (abs_nonneg _) (by positivity)
        _ = π / 3 := by field_simp; ring
    have : Real.cos (π / 3) ≤ Real.cos (2 * π * k * y) := by
      rw [← Real.cos_abs (2 * π * k * y)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
    rwa [Real.cos_pi_div_three] at this
  calc (m : ℝ) / 2 = ∑ k ∈ Finset.range m, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum this


lemma continuous_D (m : ℕ) : Continuous (D m) := by
  unfold D
  exact continuous_finsetSum _ fun k _ => Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)

/-- The Jackson-type kernel `‖D m y‖⁴`. -/
noncomputable def K4 (m : ℕ) (y : ℝ) : ℝ := ‖D m y‖ ^ 4

lemma continuous_K4 (m : ℕ) : Continuous (K4 m) :=
  ((continuous_D m).norm).pow 4

lemma K4_nonneg (m : ℕ) (y : ℝ) : 0 ≤ K4 m y := by unfold K4; positivity

lemma K4_le (m : ℕ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    K4 m y ≤ 2 * (m : ℝ) ^ 4 / (1 + 16 * (m : ℝ) ^ 4 * y ^ 4) := by
  unfold K4
  set X := ‖D m y‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have h1 : X ≤ m := norm_D_le m y
  have h2 : X * (2 * |y|) ≤ 1 := norm_D_mul_two_abs_le m hy
  have h1' : X ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ hX0 h1 4
  have h2' : (X * (2 * |y|)) ^ 4 ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) h2 4
    simpa using this
  have hy4 : |y| ^ 4 = y ^ 4 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have h3 : X ^ 4 * (16 * y ^ 4) ≤ 1 := by
    have : (X * (2 * |y|)) ^ 4 = X ^ 4 * (16 * y ^ 4) := by rw [← hy4]; ring
    linarith
  have hpos : 0 < 1 + 16 * (m : ℝ) ^ 4 * y ^ 4 := by positivity
  rw [le_div_iff₀ hpos]
  have hm4 : (0:ℝ) ≤ (m : ℝ) ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hm4]

lemma K4_ge (m : ℕ) {y : ℝ} (hy : |y| ≤ 1 / (6 * m)) : ((m : ℝ) / 2) ^ 4 ≤ K4 m y := by
  unfold K4
  have h := half_le_re_D m hy
  have h' : (D m y).re ≤ ‖D m y‖ := Complex.re_le_norm _
  exact pow_le_pow_left₀ (by positivity) (h.trans h') 4

lemma integral_K4_ge {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ 3 / 48 ≤ ∫ y in (-1/2 : ℝ)..(1/2), K4 m y := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set δ : ℝ := 1 / (6 * m) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsub : ∫ y in (-δ)..δ, K4 m y ≤ ∫ y in (-1/2 : ℝ)..(1/2), K4 m y := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall fun y => K4_nonneg m y
    · exact (continuous_K4 m).intervalIntegrable _ _
  have hconst : ∫ y in (-δ)..δ, ((m : ℝ) / 2) ^ 4 ≤ ∫ y in (-δ)..δ, K4 m y := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact (continuous_K4 m).intervalIntegrable _ _
    · intro y hy
      apply K4_ge
      rw [abs_le]; exact ⟨by linarith [hy.1], hy.2⟩
  have hval : ∫ y in (-δ)..δ, ((m : ℝ) / 2) ^ 4 = (m : ℝ) ^ 3 / 48 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hδ]
    field_simp; ring
  linarith

lemma moment_majorant_integral (m : ℕ) :
    ∫ y in (-1/2 : ℝ)..(1/2), |y| * (2 * (m : ℝ) ^ 4 / (1 + 16 * (m : ℝ) ^ 4 * y ^ 4)) =
      (m : ℝ) ^ 2 / 2 * Real.arctan ((m : ℝ) ^ 2) := by
  set g : ℝ → ℝ := fun y => |y| * (2 * (m : ℝ) ^ 4 / (1 + 16 * (m : ℝ) ^ 4 * y ^ 4)) with hg
  have hpos : ∀ y : ℝ, 0 < 1 + 16 * (m : ℝ) ^ 4 * y ^ 4 := fun y => by positivity
  have gcont : Continuous g := by
    apply continuous_abs.mul
    exact continuous_const.div (by fun_prop) (fun y => (hpos y).ne')
  have geven : ∀ y, g (-y) = g y := by
    intro y
    simp only [hg]
    rw [abs_neg, show (-y) ^ 4 = y ^ 4 by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (gcont.intervalIntegrable (μ := volume) (-1/2 : ℝ) 0)
    (gcont.intervalIntegrable (μ := volume) 0 (1/2 : ℝ))
  have hleft : ∫ y in (-1/2 : ℝ)..0, g y = ∫ y in (0:ℝ)..(1/2), g y := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1/2) g
    simp only [geven] at this
    rw [this]; norm_num
  -- FTC on [0, 1/2]
  have hF : ∀ y ∈ Set.uIcc (0:ℝ) (1/2),
      HasDerivAt (fun y => (m : ℝ) ^ 2 / 4 * Real.arctan (4 * (m : ℝ) ^ 2 * y ^ 2)) (g y) y := by
    intro y hy
    have hy0 : 0 ≤ y := by
      rcases hy with ⟨h1, _⟩; simpa using h1
    have h1 : HasDerivAt (fun y : ℝ => 4 * (m : ℝ) ^ 2 * y ^ 2) (4 * (m : ℝ) ^ 2 * (2 * y)) y := by
      have := (hasDerivAt_pow 2 y).const_mul (4 * (m : ℝ) ^ 2)
      simpa using this
    have h2 := (h1.arctan).const_mul ((m : ℝ) ^ 2 / 4)
    show HasDerivAt _ (|y| * (2 * (m : ℝ) ^ 4 / (1 + 16 * (m : ℝ) ^ 4 * y ^ 4))) y
    rw [abs_of_nonneg hy0]
    refine h2.congr_deriv ?_
    have := hpos y
    have h4 : (1 + (4 * (m:ℝ) ^ 2 * y ^ 2) ^ 2) = 1 + 16 * (m : ℝ) ^ 4 * y ^ 4 := by ring
    rw [h4]
    field_simp
  have hright : ∫ y in (0:ℝ)..(1/2), g y = (m : ℝ) ^ 2 / 4 * Real.arctan ((m : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (gcont.intervalIntegrable _ _)]
    show (m:ℝ)^2/4 * Real.arctan (4 * (m:ℝ)^2 * (1/2)^2) -
      (m:ℝ)^2/4 * Real.arctan (4 * (m:ℝ)^2 * 0^2) = _
    rw [show (4:ℝ) * (m:ℝ)^2 * (1/2)^2 = (m:ℝ)^2 by ring]
    simp
  rw [← hsplit, hleft, hright]; ring

lemma integral_moment_K4_le (m : ℕ) :
    ∫ y in (-1/2 : ℝ)..(1/2), |y| * K4 m y ≤ Real.pi * (m : ℝ) ^ 2 / 4 := by
  have hpos : ∀ y : ℝ, 0 < 1 + 16 * (m : ℝ) ^ 4 * y ^ 4 := fun y => by positivity
  have h1 : ∫ y in (-1/2 : ℝ)..(1/2), |y| * K4 m y ≤
      ∫ y in (-1/2 : ℝ)..(1/2), |y| * (2 * (m : ℝ) ^ 4 / (1 + 16 * (m : ℝ) ^ 4 * y ^ 4)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (continuous_abs.mul (continuous_K4 m)).intervalIntegrable _ _
    · exact (continuous_abs.mul (continuous_const.div (by fun_prop)
        (fun y => (hpos y).ne'))).intervalIntegrable _ _
    · intro y hy
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg y)
      apply K4_le
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  rw [moment_majorant_integral] at h1
  have h2 : Real.arctan ((m : ℝ) ^ 2) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have h3 : (m : ℝ) ^ 2 / 2 * Real.arctan ((m : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 / 2 * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith


/-- `E k y = e^{2πiky}`. -/
noncomputable def E (k : ℤ) (y : ℝ) : ℂ := Complex.exp (2 * π * I * k * y)

lemma continuous_E (k : ℤ) : Continuous (E k) := by
  unfold E; fun_prop

lemma E_mul (k l : ℤ) (y : ℝ) : E k y * E l y = E (k + l) y := by
  unfold E; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_E (k : ℤ) (y : ℝ) : (starRingEnd ℂ) (E k y) = E (-k) y := by
  unfold E; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast; ring

lemma D_eq (m : ℕ) (y : ℝ) : D m y = ∑ a ∈ Finset.range m, E a y := by
  unfold D E; simp

lemma K4_eq (m : ℕ) (y : ℝ) : ((K4 m y : ℝ) : ℂ) =
    ∑ a ∈ Finset.range m, ∑ c ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ d ∈ Finset.range m,
      E ((a : ℤ) + -(b : ℤ) + ((c : ℤ) + -(d : ℤ))) y := by
  have hP : D m y * (starRingEnd ℂ) (D m y) =
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, E ((a : ℤ) + -(b : ℤ)) y := by
    rw [D_eq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [conj_E, E_mul]
  have h4 : ((K4 m y : ℝ) : ℂ) =
      (D m y * (starRingEnd ℂ) (D m y)) * (D m y * (starRingEnd ℂ) (D m y)) := by
    rw [Complex.mul_conj']; unfold K4; push_cast; ring
  rw [h4, hP, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rw [E_mul]

lemma integral_E_mul_eq_zero {f : ℝ → ℂ} (hper : Function.Periodic f 1) (k : ℤ)
    (hk : ∫ x in (0:ℝ)..1, f x * Complex.exp (-(2 * π * I * k * x)) = 0) (x : ℝ) :
    ∫ y in (-1/2:ℝ)..(1/2), E k y * f (x - y) = 0 := by
  set g : ℝ → ℂ := fun u => E k x * (f u * Complex.exp (-(2 * π * I * k * u))) with hg
  have h1 : ∀ y, E k y * f (x - y) = g (x - y) := by
    intro y
    simp only [hg, E]
    rw [mul_comm (f (x - y)), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hper' : Function.Periodic (fun u => f u * Complex.exp (-(2 * π * I * k * u))) 1 := by
    intro u
    simp only
    rw [hper u]
    congr 1
    have : -(2 * π * I * k * ((u + 1 : ℝ) : ℂ)) = -(2 * π * I * k * u) + (-k : ℤ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc ∫ y in (-1/2:ℝ)..(1/2), E k y * f (x - y) = ∫ y in (-1/2:ℝ)..(1/2), g (x - y) := by
        congr 1; ext y; exact h1 y
    _ = ∫ u in (x - 1/2)..(x - 1/2 + 1), g u := by
        rw [intervalIntegral.integral_comp_sub_left g x]; congr 1 <;> ring
    _ = E k x * ∫ u in (x - 1/2)..(x - 1/2 + 1), f u * Complex.exp (-(2 * π * I * k * u)) := by
        simp only [hg]; rw [intervalIntegral.integral_const_mul]
    _ = 0 := by
        rw [hper'.intervalIntegral_add_eq (x - 1/2) 0, zero_add, hk, mul_zero]

/-- A kernel `g` is admissible for `f` if it is continuous and annihilates all translates of `f`. -/
def Adm (f : ℝ → ℂ) (g : ℝ → ℂ) : Prop :=
  Continuous g ∧ ∀ x, ∫ y in (-1/2:ℝ)..(1/2), g y * f (x - y) = 0

lemma adm_sum {f : ℝ → ℂ} (hf : Continuous f) {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Adm f (g i)) : Adm f (fun y => ∑ i ∈ s, g i y) := by
  refine ⟨continuous_finsetSum _ fun i hi => (h i hi).1, fun x => ?_⟩
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_eq_zero fun i hi => (h i hi).2 x
  · intro i hi
    exact ((h i hi).1.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _

lemma adm_K4 {n m : ℕ} (hmn : 2 * m ≤ n + 1) {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f 1)
    (hcoef : ∀ j : ℤ, |j| < n → ∫ x in (0:ℝ)..1, f x * Complex.exp (-(2 * π * I * j * x)) = 0) :
    Adm f (fun y => ((K4 m y : ℝ) : ℂ)) := by
  have : (fun y => ((K4 m y : ℝ) : ℂ)) = fun y => ∑ a ∈ Finset.range m, ∑ c ∈ Finset.range m,
      ∑ b ∈ Finset.range m, ∑ d ∈ Finset.range m,
        E ((a : ℤ) + -(b : ℤ) + ((c : ℤ) + -(d : ℤ))) y := by
    funext y; exact K4_eq m y
  rw [this]
  refine adm_sum hf _ _ fun a ha => adm_sum hf _ _ fun c hc => adm_sum hf _ _ fun b hb =>
    adm_sum hf _ _ fun d hd => ?_
  refine ⟨continuous_E _, fun x => integral_E_mul_eq_zero hper _ (hcoef _ ?_) x⟩
  simp only [Finset.mem_range] at ha hb hc hd
  rw [abs_lt]; constructor <;> omega

lemma sub_eq_integral {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    f x - f (x - y) = ∫ τ in (0:ℝ)..1, (y : ℂ) * deriv f (x - y + τ * y) := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hderiv : ∀ τ ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun τ : ℝ => f (x - y + τ * y)) ((y : ℂ) * deriv f (x - y + τ * y)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun τ : ℝ => x - y + τ * y) y τ := by
      simpa using ((hasDerivAt_id τ).mul_const y).const_add (x - y)
    have h2 := (hd (x - y + τ * y)).hasDerivAt.scomp τ h1
    simpa [Function.comp_def, Complex.real_smul] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · exact (continuous_const.mul (hcd.comp (by fun_prop))).intervalIntegrable _ _

lemma enorm_ofReal_complex (r : ℝ) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal |r| := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

lemma pointwise_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {ρ : ℝ → ℝ} (hρc : Continuous ρ)
    (hρnn : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y in (-1/2:ℝ)..(1/2), ρ y = 1)
    (hρ0 : ∀ x, ∫ y in (-1/2:ℝ)..(1/2), (ρ y : ℂ) * f (x - y) = 0) (x : ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ∫⁻ τ in Set.Ioc (0:ℝ) 1,
      ENNReal.ofReal (ρ y * |y|) * ‖deriv f (x - y + τ * y)‖ₑ := by
  have hfc : Continuous f := hf.continuous
  have hρ1' : ∫ y in (-1/2:ℝ)..(1/2), (ρ y : ℂ) = 1 := by
    rw [intervalIntegral.integral_ofReal, hρ1]; simp
  have hrep : f x = ∫ y in (-1/2:ℝ)..(1/2), (ρ y : ℂ) * (f x - f (x - y)) := by
    have e : ∀ y, (ρ y : ℂ) * (f x - f (x - y)) = (ρ y : ℂ) * f x - (ρ y : ℂ) * f (x - y) :=
      fun y => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const, hρ1', hρ0 x]
    · ring
    · exact ((Complex.continuous_ofReal.comp hρc).mul continuous_const).intervalIntegrable _ _
    · exact ((Complex.continuous_ofReal.comp hρc).mul
        (hfc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hdiff : ∀ y, ‖f x - f (x - y)‖ₑ ≤
      ∫⁻ τ in Set.Ioc (0:ℝ) 1, ENNReal.ofReal |y| * ‖deriv f (x - y + τ * y)‖ₑ := by
    intro y
    rw [sub_eq_integral hf x y, intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; ext τ; rw [enorm_mul, enorm_ofReal_complex]
  calc ‖f x‖ₑ = ‖∫ y in (-1/2:ℝ)..(1/2), (ρ y : ℂ) * (f x - f (x - y))‖ₑ := by rw [← hrep]
    _ ≤ ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ‖(ρ y : ℂ) * (f x - f (x - y))‖ₑ := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ENNReal.ofReal (ρ y) * ‖f x - f (x - y)‖ₑ := by
        congr 1; ext y; rw [enorm_mul, enorm_ofReal_complex, abs_of_nonneg (hρnn y)]
    _ ≤ ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ENNReal.ofReal (ρ y) *
          ∫⁻ τ in Set.Ioc (0:ℝ) 1, ENNReal.ofReal |y| * ‖deriv f (x - y + τ * y)‖ₑ :=
        lintegral_mono fun y => mul_le_mul_right (hdiff y) _
    _ = _ := by
        congr 1; ext y
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext τ
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hρnn y)]


lemma young_lintegral {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {F : X → ℝ≥0∞} {w : Z → ℝ≥0∞} {H : X → Z → ℝ≥0∞}
    (hw : Measurable w) (hH : Measurable (Function.uncurry H))
    (hF : ∀ x, F x ≤ ∫⁻ z, w z * H x z ∂ν) {B : ℝ≥0∞}
    (hB : ∀ z, ∫⁻ x, H x z ^ p ∂μ ≤ B) :
    ∫⁻ x, F x ^ p ∂μ ≤ (∫⁻ z, w z ∂ν) ^ p * B := by
  set W := ∫⁻ z, w z ∂ν with hW
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  have hHx : ∀ x, Measurable (H x) := fun x => hH.comp measurable_prodMk_left
  have hHz : ∀ z, Measurable (fun x => H x z) := fun z => hH.comp measurable_prodMk_right
  have hJ : Measurable (Function.uncurry fun x z => w z * H x z ^ p) :=
    (hw.comp measurable_snd).mul (hH.pow_const p)
  have hq : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have hpt : ∀ x, F x ^ p ≤ (∫⁻ z, w z * H x z ^ p ∂ν) * W ^ (p - 1) := by
    intro x
    have hhold : ∫⁻ z, w z * H x z ∂ν ≤
        (∫⁻ z, w z * H x z ^ p ∂ν) ^ (1 / p) * W ^ (1 - 1 / p) := by
      have key := ENNReal.lintegral_mul_norm_pow_le (μ := ν)
        (f := fun z => w z * H x z ^ p) (g := w)
        ((hw.mul ((hHx x).pow_const p)).aemeasurable) hw.aemeasurable
        (by positivity : (0:ℝ) ≤ 1 / p) hq (by ring)
      refine le_trans (le_of_eq ?_) key
      congr 1; ext z
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / p), ← ENNReal.rpow_mul,
        mul_one_div_cancel hpne, ENNReal.rpow_one, mul_comm (w z ^ (1 / p)) (H x z), mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hq,
        show 1 / p + (1 - 1 / p) = (1:ℝ) by ring, ENNReal.rpow_one, mul_comm]
    calc F x ^ p ≤ (∫⁻ z, w z * H x z ∂ν) ^ p := ENNReal.rpow_le_rpow (hF x) hp0.le
      _ ≤ ((∫⁻ z, w z * H x z ^ p ∂ν) ^ (1 / p) * W ^ (1 - 1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hhold hp0.le
      _ = (∫⁻ z, w z * H x z ^ p ∂ν) * W ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hpne, ENNReal.rpow_one,
            show (1 - 1 / p) * p = p - 1 by rw [sub_mul, one_mul, one_div_mul_cancel hpne]]
  calc ∫⁻ x, F x ^ p ∂μ ≤ ∫⁻ x, (∫⁻ z, w z * H x z ^ p ∂ν) * W ^ (p - 1) ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, ∫⁻ z, w z * H x z ^ p ∂ν ∂μ) * W ^ (p - 1) :=
        lintegral_mul_const _ hJ.lintegral_prod_right'
    _ = (∫⁻ z, ∫⁻ x, w z * H x z ^ p ∂μ ∂ν) * W ^ (p - 1) := by
        rw [lintegral_lintegral_swap hJ.aemeasurable]
    _ = (∫⁻ z, w z * ∫⁻ x, H x z ^ p ∂μ ∂ν) * W ^ (p - 1) := by
        congr 1
        refine lintegral_congr fun z => ?_
        exact lintegral_const_mul _ ((hHz z).pow_const p)
    _ ≤ (∫⁻ z, w z * B ∂ν) * W ^ (p - 1) := by
        gcongr with z
        exact hB z
    _ = W ^ p * B := by
        rw [lintegral_mul_const _ hw, ← hW]
        have : W ^ p = W * W ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
        rw [this]; ring

lemma lintegral_Ioc_comp_add {g : ℝ → ℂ} (hg : Continuous g) (hper : Function.Periodic g 1)
    {q : ℝ} (hq : 0 ≤ q) (c : ℝ) :
    ∫⁻ x in Set.Ioc (0:ℝ) 1, ‖g (x + c)‖ₑ ^ q = ∫⁻ x in Set.Ioc (0:ℝ) 1, ‖g x‖ₑ ^ q := by
  set h : ℝ → ℝ := fun x => ‖g x‖ ^ q with hh
  have hhc : Continuous h := hg.norm.rpow_const (fun _ => Or.inr hq)
  have hhper : Function.Periodic h 1 := fun x => by simp only [hh, hper x]
  have hconv : ∀ x, ‖g x‖ₑ ^ q = ENNReal.ofReal (h x) := by
    intro x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq]
  have hnn : ∀ x, 0 ≤ h x := fun x => Real.rpow_nonneg (norm_nonneg _) q
  have hint1 : Integrable (fun x => h (x + c)) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    ((hhc.comp (continuous_add_const c)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : Integrable h (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (hhc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  simp_rw [hconv]
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun x => hnn _),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => hnn _)]
  congr 1
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right h c, zero_add, add_comm 1 c,
    hhper.intervalIntegral_add_eq c 0, zero_add]

lemma enorm_le_eLpNormEssSup_of_periodic {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g 1) (t : ℝ) :
    ‖g t‖ₑ ≤ eLpNormEssSup g (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
  set M := eLpNormEssSup g (volume.restrict (Set.Ioc (0:ℝ) 1))
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0:ℝ) 1)), ‖g x‖ₑ ≤ M := ae_le_eLpNormEssSup
  rw [ae_restrict_iff' measurableSet_Ioc] at hae
  have hIoo : Set.Ioo (0:ℝ) 1 ⊆ {x | ‖g x‖ₑ ≤ M} := by
    intro x hx
    by_contra hcon
    have hU : IsOpen (Set.Ioo (0:ℝ) 1 ∩ {x | M < ‖g x‖ₑ}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hg.enorm)
    have hU0 : volume (Set.Ioo (0:ℝ) 1 ∩ {x | M < ‖g x‖ₑ}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae)
      intro y hy
      show ¬(y ∈ Set.Ioc 0 1 → ‖g y‖ₑ ≤ M)
      intro himp
      exact absurd (himp (Set.Ioo_subset_Ioc_self hy.1)) (not_le.mpr hy.2)
    have hempty := (hU.measure_eq_zero_iff volume).mp hU0
    have hcon' : ¬ (‖g x‖ₑ ≤ M) := hcon
    have hmem : x ∈ Set.Ioo (0:ℝ) 1 ∩ {x | M < ‖g x‖ₑ} :=
      ⟨hx, (show M < ‖g x‖ₑ from not_le.mp hcon')⟩
    rw [hempty] at hmem
    exact hmem
  have hIcc : Set.Icc (0:ℝ) 1 ⊆ {x | ‖g x‖ₑ ≤ M} := by
    rw [← closure_Ioo zero_ne_one]
    exact (isClosed_le hg.enorm continuous_const).closure_subset_iff.mpr hIoo
  have hft : g t = g (Int.fract t) := by
    rw [Int.fract, ← hper.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [hft]
  exact hIcc ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

lemma periodic_deriv {f : ℝ → ℂ} (hper : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  have := deriv_comp_add_const (f := f) (a := 1) (x := x)
  rw [← this]
  congr 1
  funext y; exact hper y


theorem main_ineq : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : ENNReal), 1 ≤ p → ∀ f : ℝ → ℂ,
    ContDiff ℝ 1 f → Function.Periodic f 1 →
    (∀ j : ℤ, |j| < n →
      ∫ x in (0 : ℝ)..1, f x * Complex.exp (-(2 * Real.pi * I * j * x)) = 0) →
    ENNReal.ofReal (C * n) * eLpNorm f p (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
      eLpNorm (deriv f) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine ⟨1 / (24 * Real.pi), by positivity, ?_⟩
  intro n p hp f hf hper hcoef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (n + 1) / 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 * m ≤ n + 1 := by omega
  have hm3 : n ≤ 2 * m := by omega
  have hfc : Continuous f := hf.continuous
  have hcd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hperd : Function.Periodic (deriv f) 1 := periodic_deriv hper
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hmne : (m:ℝ) ≠ 0 := hmpos.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ y in (-1/2:ℝ)..(1/2), K4 m y := ⟨_, rfl⟩
  have hZge : (m:ℝ) ^ 3 / 48 ≤ Z := by rw [hZ]; exact integral_K4_ge hm1
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZge
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun y => K4 m y / Z := ⟨_, rfl⟩
  have hρc : Continuous ρ := by rw [hρ]; exact (continuous_K4 m).div_const Z
  have hρnn : ∀ y, 0 ≤ ρ y := fun y => by
    simp only [hρ]; exact div_nonneg (K4_nonneg m y) hZpos.le
  have hρ1 : ∫ y in (-1/2:ℝ)..(1/2), ρ y = 1 := by
    simp only [hρ]; rw [intervalIntegral.integral_div, ← hZ]; exact div_self hZpos.ne'
  have hadm := adm_K4 hm2 hfc hper hcoef
  have hρ0 : ∀ x, ∫ y in (-1/2:ℝ)..(1/2), (ρ y : ℂ) * f (x - y) = 0 := by
    intro x
    have e : ∀ y, (ρ y : ℂ) * f (x - y) = ((Z⁻¹ : ℝ) : ℂ) * (((K4 m y : ℝ) : ℂ) * f (x - y)) := by
      intro y; simp only [hρ]; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, hadm.2 x, mul_zero]
  obtain ⟨Wr, hWr⟩ : ∃ Wr : ℝ, Wr = ∫ y in (-1/2:ℝ)..(1/2), ρ y * |y| := ⟨_, rfl⟩
  have hWr_eq : Wr = (∫ y in (-1/2:ℝ)..(1/2), |y| * K4 m y) / Z := by
    rw [hWr, ← intervalIntegral.integral_div]
    congr 1; ext y; simp only [hρ]; ring
  have hWr_le : Wr ≤ 12 * Real.pi / m := by
    rw [hWr_eq, div_le_iff₀ hZpos]
    calc ∫ y in (-1/2:ℝ)..(1/2), |y| * K4 m y ≤ Real.pi * (m:ℝ) ^ 2 / 4 := integral_moment_K4_le m
      _ = 12 * Real.pi / m * ((m:ℝ) ^ 3 / 48) := by field_simp; ring
      _ ≤ 12 * Real.pi / m * Z := by gcongr
  have hCW : 1 / (24 * Real.pi) * n * Wr ≤ 1 := by
    have hn' : (n:ℝ) ≤ 2 * m := by exact_mod_cast hm3
    calc 1 / (24 * Real.pi) * n * Wr ≤ 1 / (24 * Real.pi) * n * (12 * Real.pi / m) := by gcongr
      _ = n / (2 * m) := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hn'
  have hpt := pointwise_bound hf hρc hρnn hρ1 hρ0
  have hmeasρ : Measurable fun y => ENNReal.ofReal (ρ y * |y|) :=
    ((hρc.mul continuous_abs).measurable).ennreal_ofReal
  have hWl : ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ENNReal.ofReal (ρ y * |y|) = ENNReal.ofReal Wr := by
    rw [hWr, intervalIntegral.integral_of_le (by norm_num), ofReal_integral_eq_lintegral_ofReal]
    · exact ((hρc.mul continuous_abs).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact ae_of_all _ fun y => mul_nonneg (hρnn y) (abs_nonneg y)
  have hvol : (volume.restrict (Set.Ioc (0:ℝ) 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp
  suffices hmain : eLpNorm f p (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
      ENNReal.ofReal Wr * eLpNorm (deriv f) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) by
    calc ENNReal.ofReal (1 / (24 * Real.pi) * n) * eLpNorm f p (volume.restrict (Set.Ioc (0 : ℝ) 1))
        ≤ ENNReal.ofReal (1 / (24 * Real.pi) * n) *
          (ENNReal.ofReal Wr * eLpNorm (deriv f) p (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
          mul_le_mul_right hmain _
      _ = ENNReal.ofReal (1 / (24 * Real.pi) * n * Wr) *
          eLpNorm (deriv f) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ 1 * eLpNorm (deriv f) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          mul_le_mul_left (ENNReal.ofReal_le_one.mpr hCW) _
      _ = _ := one_mul _
  by_cases hptop : p = ⊤
  · subst hptop
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
    have hsup := enorm_le_eLpNormEssSup_of_periodic hcd hperd
    refine eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => ?_)
    calc ‖f x‖ₑ ≤ _ := hpt x
      _ ≤ ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ∫⁻ τ in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (ρ y * |y|) *
            eLpNormEssSup (deriv f) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
          lintegral_mono fun y => lintegral_mono fun τ => mul_le_mul_right (hsup _) _
      _ = ∫⁻ y in Set.Ioc (-1/2:ℝ) (1/2), ENNReal.ofReal (ρ y * |y|) *
            eLpNormEssSup (deriv f) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
          congr 1; ext y; rw [lintegral_const, hvol, mul_one]
      _ = ENNReal.ofReal Wr * eLpNormEssSup (deriv f) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
          rw [lintegral_mul_const _ hmeasρ, hWl]
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hq1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hptop hp
      simpa using this
    have hq0 : 0 < p.toReal := by linarith
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
    have hw : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1 * |z.1|) :=
      hmeasρ.comp measurable_fst
    have hH : Measurable (Function.uncurry fun (x : ℝ) (z : ℝ × ℝ) =>
        ‖deriv f (x - z.1 + z.2 * z.1)‖ₑ) :=
      (hcd.enorm.comp (by fun_prop :
        Continuous fun q : ℝ × (ℝ × ℝ) => q.1 - q.2.1 + q.2.2 * q.2.1)).measurable
    have hWν : ∫⁻ z, ENNReal.ofReal (ρ z.1 * |z.1|) ∂((volume.restrict (Set.Ioc (-1/2:ℝ) (1/2))).prod
        (volume.restrict (Set.Ioc (0:ℝ) 1))) = ENNReal.ofReal Wr := by
      rw [lintegral_prod _ hw.aemeasurable, ← hWl]
      refine lintegral_congr fun y => ?_
      dsimp only
      rw [lintegral_const, hvol, mul_one]
    have hF : ∀ x, ‖f x‖ₑ ≤ ∫⁻ z, ENNReal.ofReal (ρ z.1 * |z.1|) * ‖deriv f (x - z.1 + z.2 * z.1)‖ₑ
        ∂((volume.restrict (Set.Ioc (-1/2:ℝ) (1/2))).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
      intro x
      have hmeasx : Measurable fun z : ℝ × ℝ =>
          ENNReal.ofReal (ρ z.1 * |z.1|) * ‖deriv f (x - z.1 + z.2 * z.1)‖ₑ :=
        hw.mul ((hcd.enorm.comp (by fun_prop :
          Continuous fun z : ℝ × ℝ => x - z.1 + z.2 * z.1)).measurable)
      rw [lintegral_prod _ hmeasx.aemeasurable]
      exact hpt x
    have hB : ∀ z : ℝ × ℝ, ∫⁻ x, ‖deriv f (x - z.1 + z.2 * z.1)‖ₑ ^ p.toReal
        ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) ≤
        ∫⁻ x, ‖deriv f x‖ₑ ^ p.toReal ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) := by
      intro z
      refine le_of_eq ?_
      rw [← lintegral_Ioc_comp_add hcd hperd hq0.le (-z.1 + z.2 * z.1)]
      refine lintegral_congr fun x => ?_
      rw [show x - z.1 + z.2 * z.1 = x + (-z.1 + z.2 * z.1) by ring]
    have hY := young_lintegral (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      (ν := (volume.restrict (Set.Ioc (-1/2:ℝ) (1/2))).prod (volume.restrict (Set.Ioc (0:ℝ) 1)))
      (F := fun x => ‖f x‖ₑ) (w := fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1 * |z.1|))
      (H := fun (x : ℝ) (z : ℝ × ℝ) => ‖deriv f (x - z.1 + z.2 * z.1)‖ₑ) hq1 hw hH hF hB
    beta_reduce at hY
    rw [hWν] at hY
    calc (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal Wr ^ p.toReal *
            ∫⁻ x, ‖deriv f x‖ₑ ^ p.toReal ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hY (by positivity)
      _ = ENNReal.ofReal Wr *
            (∫⁻ x, ‖deriv f x‖ₑ ^ p.toReal ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]


/-- The same inequality in the form of the catalogue statement: `n ≥ 1`, coefficients indexed by
`j.natAbs < n`, and norms over `(0, 1)`. -/
theorem main_ineq' : ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℝ → ℂ),
        Function.Periodic f 1 → ContDiff ℝ 1 f →
        (∀ j : ℤ, j.natAbs < n →
          ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * j * x) = 0) →
        ENNReal.ofReal (C * n) * eLpNorm f p (volume.restrict (Set.Ioo 0 1)) ≤
          eLpNorm (deriv f) p (volume.restrict (Set.Ioo 0 1)) := by
  obtain ⟨C, hC, h⟩ := main_ineq
  refine ⟨C, hC, fun n _ p hp f hper hf hcoef => ?_⟩
  have hres : volume.restrict (Set.Ioo (0:ℝ) 1) = volume.restrict (Set.Ioc (0:ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hres]
  refine h n p hp f hf hper fun j hj => ?_
  have hj' : j.natAbs < n := by
    have e := Int.natCast_natAbs j
    omega
  rw [← hcoef j hj']
  congr 1; ext x; congr 2; ring

end MO389201

theorem OMA.solution : type_of% @OMA.S_mo_389201.main := MO389201.main_ineq'
