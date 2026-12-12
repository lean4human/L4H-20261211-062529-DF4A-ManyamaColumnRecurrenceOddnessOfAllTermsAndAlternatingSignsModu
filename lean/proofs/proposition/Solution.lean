import Target

open PowerSeries

lemma df_integral_zero (f : PowerSeries ℚ) : constantCoeff (integ f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, integ, coeff_mk, ite_eq_left rfl]

lemma df_pow_agree {a b : PowerSeries ℚ} {n : ℕ}
    (h : ∀ i < n, coeff i a = coeff i b) (k : ℕ) :
    ∀ i < n, coeff i (a ^ k) = coeff i (b ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
    have hp : p + q = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    dsimp only
    rw [ih p (by omega), h q (by omega)]

noncomputable def df_step (a : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (integ (a ^ 4)) coshSeries

lemma df_gain {a b : PowerSeries ℚ} {n : ℕ}
    (h : ∀ i < n, coeff i a = coeff i b) :
    ∀ i < n + 1, coeff i (df_step a) = coeff i (df_step b) := by
  have ht : ∀ j < n + 1, coeff j (integ (a ^ 4)) = coeff j (integ (b ^ 4)) := by
    intro j hj
    simp only [integ, coeff_mk]
    split
    · rfl
    · rw [df_pow_agree h 4 (j - 1) (by omega)]
  intro i hi
  unfold df_step
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero (df_integral_zero _)),
      coeff_subst' (HasSubst.of_constantCoeff_zero (df_integral_zero _))]
  exact finsum_congr fun d => by rw [df_pow_agree ht d i hi]

lemma df_stable (n m : ℕ) (hm : n ≤ m) :
    ∀ i < n, coeff i (df_step^[n] 0) = coeff i (df_step^[m] 0) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact df_gain (ih m (by omega))

lemma df_exists : ∃ c : PowerSeries ℚ, IsSol c := by
  let c := PowerSeries.mk fun i => coeff i (df_step^[i + 1] 0)
  refine ⟨c, ?_⟩
  change c = df_step c
  ext i
  have h : ∀ j < i, coeff j (df_step^[i] 0) = coeff j c := by
    intro j hj
    unfold c
    rw [coeff_mk]
    exact (df_stable (j + 1) i hj j (Nat.lt_succ_self j)).symm
  change coeff i (PowerSeries.mk _) = _
  rw [coeff_mk, Function.iterate_succ_apply']
  exact df_gain h i (Nat.lt_succ_self i)

lemma df_integral_deriv (f : PowerSeries ℚ) : derivative (integ f) = f := by
  ext i
  rw [coeff_derivative]
  simp only [integ, coeff_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)

lemma df_cosh_twice : derivative (derivative coshSeries) = coshSeries := by
  ext i
  rw [coeff_derivative, coeff_derivative]
  have he : Even (i + 1 + 1) ↔ Even i := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  simp only [coshSeries, coeff_mk, he]
  split
  · rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hf : (i.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · simp

lemma df_system {c : PowerSeries ℚ} (hc : IsSol c) :
    constantCoeff c = 1 ∧ ∃ s : PowerSeries ℚ, constantCoeff s = 0 ∧
      derivative c = s * c ^ 4 ∧ derivative s = c ^ 5 := by
  let t := integ (c ^ 4)
  have ht : constantCoeff t = 0 := df_integral_zero _
  have hs := HasSubst.of_constantCoeff_zero ht
  have hd : derivative t = c ^ 4 := df_integral_deriv _
  have h : c = coshSeries.subst t := hc
  have hct (f : PowerSeries ℚ) : constantCoeff (f.subst t) = constantCoeff f :=
    constantCoeff_subst_of_constantCoeff_zero ht f
  refine ⟨?_, (derivative coshSeries).subst t, ?_, ?_, ?_⟩
  · rw [h, hct, ← coeff_zero_eq_constantCoeff_apply, coshSeries, coeff_mk]
    simp
  · rw [hct, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    norm_num [coshSeries, Nat.even_iff]
  · exact (congrArg derivative h).trans (by rw [derivative_subst hs, hd])
  · rw [derivative_subst hs, df_cosh_twice, ← h, hd]
    exact (pow_succ' c 4).symm

lemma df_invariant {c s : PowerSeries ℚ} (hc : constantCoeff c = 1)
    (hs : constantCoeff s = 0) (dc : derivative c = s * c ^ 4)
    (ds : derivative s = c ^ 5) : s ^ 2 = c ^ 2 - 1 := by
  apply derivative.ext
  · rw [map_sub, derivative_one, derivative_pow, derivative_pow, ds, dc]
    norm_num
    ring
  · simp [hs, hc]

lemma df_first {c s : PowerSeries ℚ} (dc : derivative c = s * c ^ 4) (k : ℕ) :
    derivative (c ^ k) = k * (s * c ^ (k + 3)) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow, dc, Nat.succ_sub_one]
    ring

lemma df_second {c s : PowerSeries ℚ} (dc : derivative c = s * c ^ 4)
    (ds : derivative s = c ^ 5) (hi : s ^ 2 = c ^ 2 - 1) (k : ℕ) :
    derivative (derivative (c ^ k)) =
      k * ((↑(k + 4) : PowerSeries ℚ) * c ^ (k + 8)) -
      k * ((↑(k + 3) : PowerSeries ℚ) * c ^ (k + 6)) := by
  rw [df_first dc, Derivation.leibniz, Derivation.map_natCast, Derivation.leibniz,
    df_first dc, ds]
  simp only [smul_eq_mul, mul_zero, add_zero]
  calc
    _ = (k : PowerSeries ℚ) * (c ^ (k + 8) + (k + 3 : PowerSeries ℚ) *
        s ^ 2 * c ^ (k + 6)) := by push_cast; ring
    _ = _ := by rw [hi]; push_cast; ring

lemma df_normalize (f : PowerSeries ℚ) (j : ℕ) :
    ((j + 2).factorial : ℚ) * coeff (j + 2) f =
      (j.factorial : ℚ) * coeff j (derivative (derivative f)) := by
  rw [coeff_derivative, coeff_derivative, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

lemma df_base {c : PowerSeries ℚ} (hc : IsSol c) (k : ℕ) : colA c 0 k = 1 := by
  simp [colA, coeff_zero_eq_constantCoeff_apply, (df_system hc).1]

lemma df_recurrence {c : PowerSeries ℚ} (hc : IsSol c) (n k : ℕ) :
    colA c (n + 1) k = (k : ℚ) * (k + 4) * colA c n (k + 8)
      - (k : ℚ) * (k + 3) * colA c n (k + 6) := by
  obtain ⟨h0, s, hs, dc, ds⟩ := df_system hc
  unfold colA
  rw [Nat.mul_add, Nat.mul_one, df_normalize, df_second dc ds (df_invariant h0 hs dc ds),
    map_sub]
  simp only [coeff_natCast_mul]
  push_cast
  ring

def df_int : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => (k : ℤ) * (k + 4) * df_int n (k + 8)
    - (k : ℤ) * (k + 3) * df_int n (k + 6)

lemma df_cast {c : PowerSeries ℚ} (hc : IsSol c) (n k : ℕ) :
    (df_int n k : ℚ) = colA c n k := by
  induction n generalizing k with
  | zero => simp [df_int, df_base hc]
  | succ n ih =>
    rw [df_int, df_recurrence hc]
    push_cast
    rw [ih, ih]

lemma df_odd (n k : ℕ) (hk : Odd k) : Odd (df_int n k) := by
  induction n generalizing k with
  | zero => simp [df_int]
  | succ n ih =>
    have ho : Odd (k : ℤ) := (Int.odd_coe_nat _).mpr hk
    rw [df_int]
    have h4 : Even (4 : ℤ) := ⟨2, rfl⟩
    have h3 : Odd (3 : ℤ) := ⟨1, rfl⟩
    have h8 : Even (8 : ℕ) := ⟨4, rfl⟩
    exact ((ho.mul (ho.add_even h4)).mul (ih (k + 8) (hk.add_even h8))).sub_even
      (((ho.add_odd h3).mul_left _).mul_right _)

lemma df_mod (n k : ℕ) : df_int (n + 1) k ≡ (-1) ^ n * (k : ℤ) [ZMOD 3] := by
  induction n generalizing k with
  | zero =>
    simp only [df_int, pow_zero]
    rw [Int.modEq_iff_dvd]
    exact ⟨0, by ring⟩
  | succ n ih =>
    rw [df_int]
    refine ((Int.ModEq.mul_left _ (ih (k + 8))).sub
      (Int.ModEq.mul_left _ (ih (k + 6)))).trans ?_
    rw [Int.modEq_iff_dvd, pow_succ]
    refine ⟨-((-1 : ℤ) ^ n * k * (k + 5)), ?_⟩
    push_cast
    ring

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨df_exists, ?_⟩
  intro c hc
  refine ⟨df_base hc, ?_, ?_, ?_⟩
  · intro k n hn
    cases n with
    | zero => omega
    | succ n => exact df_recurrence hc n k
  · intro n
    exact ⟨df_int n 1, df_cast hc n 1, df_odd n 1 odd_one⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨df_int (n + 1) 1, df_cast hc _ _, ?_⟩
      simpa using df_mod n 1
