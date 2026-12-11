import Mathlib

open PowerSeries

-- Formal cosh series: cosh y = Σ_{m≥0} y^{2m}/(2m)!  (eq:source).
noncomputable def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 1 / (n.factorial : ℚ) else 0

-- Formal integral ∫_0^x f(t) dt.
noncomputable def integ (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) f / (n : ℚ)

-- eq:source: C(x) = cosh(∫_0^x C(t)^4 dt).
def IsSol (C : PowerSeries ℚ) : Prop :=
  C = PowerSeries.subst (integ (C ^ 4)) coshSeries

-- Section 2: A(n,k) = (2n)! [x^{2n}] C^k; a(n) = A(n,1).
noncomputable def colA (C : PowerSeries ℚ) (n k : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (C ^ k)

-- Lemma (lem:columns).
def wishpool_target_prop : Prop :=
  (∃ C : PowerSeries ℚ, IsSol C) ∧
  ∀ C : PowerSeries ℚ, IsSol C →
    (∀ k : ℕ, colA C 0 k = 1) ∧
    (∀ k n : ℕ, 1 ≤ n →
      colA C n k = (k : ℚ) * ((k : ℚ) + 4) * colA C (n - 1) (k + 8)
                   - (k : ℚ) * ((k : ℚ) + 3) * colA C (n - 1) (k + 6)) ∧
    (∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = colA C n 1 ∧ Odd z) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, (z : ℚ) = colA C n 1 ∧ z ≡ (-1) ^ (n - 1) [ZMOD 3])
