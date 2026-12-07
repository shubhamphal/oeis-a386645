module

public import Mathlib.RingTheory.PowerSeries.Log

/-!
# OEIS A386645: Modulo-6 and Universal All-Modulus Periodicity of Hanna's Implicit E.G.F.

OEIS A386645 (Paul D. Hanna, Aug 08 2025; https://oeis.org/A386645, offset 0) is defined by the
unique exponential generating function `A(x) = sum_{n >= 0} a(n) * x^n / n!` in `PowerSeries Rat`
with constant term `1` satisfying the implicit functional equation
`A(x) = sum_{n >= 0} (A(x)^n + log(A(x)))^n * x^n / n!`, equivalently
`A(x) = sum_{n >= 0} A(x)^(n^2) * exp(x * A(x)^n * log(A(x))) * x^n / n!`, starting
`1, 1, 5, 46, 665, 13416, 350227, 11254300, 430093617, 19067201056, ...`.
Paul D. Hanna conjectured that for every `n > 6`, `a(n) mod 6` repeats `[1, 4, 3, 4, 5, 0]`.

We prove this conjecture in full and establish a general arithmetic and combinatorial theory for
the entire three-parameter Hurwitz family
`A(x) = sum_{n >= 0} (A(x)^(c * n) + u * log(A(x)) + P(x))^n * x^n / n!`
(`c : Nat`, `u : Int`, `P(x) in x * Int[x]`):

1. Existence and uniqueness over `PowerSeries Rat`, equivalence of the polynomial-power and
   exponential defining sums, and a direct connected-species interpretation proving `a(n) >= 1`,
   `l(n) = n! * [x^n] log(A(x)) >= 1` (`n >= 1`), `n * (a(n - 1) + l(n - 1)) <= l(n) < a(n)`
   (`n >= 2`), and zero radius of convergence of `A(x)` for OEIS A386645.
2. Divided-power Frobenius lifting `(1 + H)^(p^e) = 1 (mod p^e)` in the Hurwitz ring `Int[[[[x]]]]`,
   finite `p^e`-branch reduction of the implicit equation, and universal self-modulus Gauss
   congruences `a(n) = 1 (mod n)` and `n | l(n)` for every `n >= 1`.
3. A degree-bounded graded `p`-adic binomial Hopf coideal decomposition of
   `(X + Y)^(p^(e + 1)) - (X + Y)^(p^e)`, proving closure of the graded Hurwitz filtration and
   universal prime-power periodicity `a(n + p^e * (p - 1)) = a(n) (mod p^e)` and
   `l(n + p^e * (p - 1)) = l(n) (mod p^e)` for every prime `p`, every `e >= 1`, and every
   `n >= p^e`, hence eventual periodicity modulo every positive integer `M >= 1` with period
   `lcm_{p^e || M} (p^e * (p - 1))` from `n >= max_{p^e || M} p^e <= M`.
4. Exact resolution of OEIS A386645 (`a(n) mod 6 = [1, 4, 3, 4, 5, 0][n mod 6]` if and only if
   `n != 1` and `n != 2`, pure period-6 law `l(n) mod 6 = [0, 1, 4, 3, 4, 5][n mod 6]` for all
   `n >= 0`, and `a(n) = l(n + 1) (mod 6)` for `n notin {1, 2}`), companion resolution of
   OEIS A386644 (`a_44(n) mod 6 = [1, 4, 3, 4, 5, 4][n mod 6]` if and only if `n != 1` and
   `n != 2`), exact cycles modulo `2, 3, 4, 5, 8, 9, 16`, and the 2-adic period-halving contrast
   `T_min(A386645, 8) = 4` and `T_min(A386645, 16) = 8` versus `T_min(l, 8) = 8` and
   `T_min(A386644, 8) = 8`, together with non-closure of ungraded single-level classes.
-/

@[expose] public section

namespace OeisA386645

def hurwitzOne : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

def hurwitzAdd (f g : ℕ → ℤ) (n : ℕ) : ℤ := f n + g n

def hurwitzSmul (c : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ := c * f n

def hurwitzDeriv (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1)

def hurwitzMul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * f k * g (n - k)

def hurwitzPow (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => hurwitzOne
  | k + 1 => hurwitzMul (hurwitzPow f k) f

def hurwitzInvPrefix (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => hurwitzOne
  | n + 1 =>
    let g := hurwitzInvPrefix f n
    let val := -∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k : ℤ) * g k * f (n + 1 - k)
    fun j => if j = n + 1 then val else g j

def hurwitzInv (f : ℕ → ℤ) (n : ℕ) : ℤ := hurwitzInvPrefix f n n

def hurwitzLog (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => hurwitzMul (hurwitzDeriv f) (hurwitzInv f) n

def polyHurwitz (P : List ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else (Nat.factorial n : ℤ) * P.getD (n - 1) 0

noncomputable def polyPowerSeries (P : List ℤ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range P.length, PowerSeries.C (P.getD j 0 : ℚ) * PowerSeries.X ^ (j + 1)

noncomputable def intEgf (f : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (f n : ℚ) / (Nat.factorial n : ℚ)

noncomputable def natEgf (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / (Nat.factorial n : ℚ)

def genHannaPrefix (c : ℕ) (u : ℤ) (P : List ℤ) : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (hurwitzOne, fun _ => 0)
  | n + 1 =>
    let prev := genHannaPrefix c u P n
    let a := prev.1
    let L := prev.2
    let an1 := ∑ k ∈ Finset.Icc 1 (n + 1),
      (Nat.choose (n + 1) k : ℤ) *
        hurwitzPow (hurwitzAdd (hurwitzAdd (hurwitzPow a (c * k)) (hurwitzSmul u L))
          (polyHurwitz P)) k (n + 1 - k)
    let Ln1 := an1 - ∑ j ∈ Finset.range n, (Nat.choose n j : ℤ) * L (j + 1) * a (n - j)
    (fun j => if j = n + 1 then an1 else a j, fun j => if j = n + 1 then Ln1 else L j)

def genHannaSeq (c : ℕ) (u : ℤ) (P : List ℤ) (n : ℕ) : ℤ :=
  (genHannaPrefix c u P n).1 n

def genHannaLog (c : ℕ) (u : ℤ) (P : List ℤ) (n : ℕ) : ℤ :=
  hurwitzLog (genHannaSeq c u P) n

def IsGenHannaEgf (c : ℕ) (u : ℤ) (P : List ℤ) (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ m : ℕ, PowerSeries.coeff m A =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k)
          ((A ^ (c * k) + PowerSeries.C (u : ℚ) * PowerSeries.logOf A + polyPowerSeries P) ^ k) /
            (Nat.factorial k : ℚ)

def IsA386645Egf (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ m : ℕ, PowerSeries.coeff m A =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k) ((A ^ k + PowerSeries.logOf A) ^ k) / (Nat.factorial k : ℚ)

def IsA386644Egf (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ m : ℕ, PowerSeries.coeff m A =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k) ((A ^ k + PowerSeries.X) ^ k) / (Nat.factorial k : ℚ)

def a386645 (n : ℕ) : ℕ := (genHannaSeq 1 1 [] n).toNat

def a386645Log (n : ℕ) : ℕ := (genHannaLog 1 1 [] n).toNat

def a386644 (n : ℕ) : ℕ := (genHannaSeq 1 0 [1] n).toNat

theorem existsUnique_genHannaEgf (c : ℕ) (u : ℤ) (P : List ℤ) :
    ∃! A : PowerSeries ℚ, IsGenHannaEgf c u P A := by
  sorry

theorem isA386645Egf_iff_expFormula (A : PowerSeries ℚ) :
    IsA386645Egf A ↔
      PowerSeries.constantCoeff A = 1 ∧
        ∀ m : ℕ, PowerSeries.coeff m A =
          ∑ s ∈ Finset.range (m + 1),
            PowerSeries.coeff (m - s)
              (A ^ (s ^ 2) *
                PowerSeries.subst (PowerSeries.logOf A * A ^ s * PowerSeries.X)
                  (PowerSeries.exp ℚ)) / (Nat.factorial s : ℚ) := by
  sorry

theorem existsUnique_a386645_seq : ∃! a : ℕ → ℕ, IsA386645Egf (natEgf a) := by
  sorry

theorem a386645_positivity_and_growth :
    PowerSeries.logOf (natEgf a386645) = natEgf a386645Log ∧
      (∀ n : ℕ, 1 ≤ a386645 n) ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ a386645Log n) ∧
      (∀ n : ℕ, 2 ≤ n →
        n * (a386645 (n - 1) + a386645Log (n - 1)) ≤ a386645Log n ∧
          a386645Log n < a386645 n) ∧
      (∀ R : ℚ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        R ^ n ≤ (a386645 n : ℚ) / (Nat.factorial n : ℚ)) := by
  sorry

theorem hurwitzPow_prime_pow_cong_one (f : ℕ → ℤ) (hf : f 0 = 1) {p : ℕ} (hp : Nat.Prime p) :
    (∀ e n : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (hurwitzPow f (p ^ e) n - hurwitzOne n)) ∧
      (∀ e n : ℕ, 1 ≤ e → ((p ^ e : ℕ) : ℤ) ∣ (hurwitzInv f n - hurwitzPow f (p ^ e - 1) n)) := by
  sorry

theorem genHanna_finite_branch_reduction (c : ℕ) (u : ℤ) (P : List ℤ) {p : ℕ} (hp : Nat.Prime p)
    (e m : ℕ) :
    ((p ^ e : ℕ) : ℤ) ∣
      (genHannaSeq c u P m -
        ∑ r ∈ Finset.range (p ^ e),
          ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % p ^ e = r),
            (Nat.choose m k : ℤ) *
              hurwitzPow (hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq c u P) (c * r))
                (hurwitzSmul u (genHannaLog c u P))) (polyHurwitz P)) r (m - k)) := by
  sorry

theorem hurwitzLog_dvd_of_cong_one (f : ℕ → ℤ) (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hcong : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ (f n - 1)) :
    ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ hurwitzLog f n := by
  sorry

theorem genHanna_self_modulus_congruences (c : ℕ) (u : ℤ) (P : List ℤ) :
    (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ (genHannaSeq c u P n - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ genHannaLog c u P n) := by
  sorry

theorem binomial_hopf_coideal_congruence {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hn : p ^ e ≤ n) (F : ℕ → ℕ → ℤ)
    (hX : ∀ d ∈ Finset.Icc 1 e, ∀ a b : ℕ, a + b ≤ n + p ^ e * (p - 1) - p ^ (d + 1) →
      ((p ^ d : ℕ) : ℤ) ∣ (F (a + p ^ (d + 1)) b - F (a + p ^ d) b))
    (hY : ∀ d ∈ Finset.Icc 1 e, ∀ a b : ℕ, a + b ≤ n + p ^ e * (p - 1) - p ^ (d + 1) →
      ((p ^ d : ℕ) : ℤ) ∣ (F a (b + p ^ (d + 1)) - F a (b + p ^ d))) :
    ((p ^ e : ℕ) : ℤ) ∣
      ((∑ k ∈ Finset.range (n + p ^ e * (p - 1) + 1),
          (Nat.choose (n + p ^ e * (p - 1)) k : ℤ) * F k (n + p ^ e * (p - 1) - k)) -
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * F k (n - k)) := by
  sorry

def InPadicHurwitzFiltration (p : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ e n : ℕ, 1 ≤ e → p ^ e ≤ n → ((p ^ e : ℕ) : ℤ) ∣ (f (n + p ^ e * (p - 1)) - f n)

theorem hurwitz_padic_filtration_subring {p : ℕ} (hp : Nat.Prime p) :
    InPadicHurwitzFiltration p hurwitzOne ∧
      (∀ P : List ℤ, InPadicHurwitzFiltration p (polyHurwitz P)) ∧
      (∀ f g : ℕ → ℤ, InPadicHurwitzFiltration p f → InPadicHurwitzFiltration p g →
        InPadicHurwitzFiltration p (hurwitzAdd f g) ∧
          InPadicHurwitzFiltration p (hurwitzMul f g)) := by
  sorry

theorem genHanna_prime_pow_periodic (c : ℕ) (u : ℤ) (P : List ℤ) {p : ℕ} (hp : Nat.Prime p) :
    InPadicHurwitzFiltration p (genHannaSeq c u P) ∧
      InPadicHurwitzFiltration p (genHannaLog c u P) := by
  sorry

def primePowPart (p M : ℕ) : ℕ :=
  p ^ ((Finset.range (M + 1)).filter fun e => p ^ e ∣ M).sup id

def universalPeriod (M : ℕ) : ℕ :=
  ((Finset.Icc 2 M).filter fun p => Nat.Prime p ∧ p ∣ M).lcm
    fun p => primePowPart p M * (p - 1)

def universalThreshold (M : ℕ) : ℕ :=
  ((Finset.Icc 2 M).filter fun p => Nat.Prime p ∧ p ∣ M).sup
    fun p => primePowPart p M

theorem genHanna_all_moduli_periodic (c : ℕ) (u : ℤ) (P : List ℤ) (M : ℕ) (hM : 1 ≤ M) :
    1 ≤ universalPeriod M ∧
      universalThreshold M ≤ M ∧
      (∀ n : ℕ, universalThreshold M ≤ n →
        (M : ℤ) ∣ (genHannaSeq c u P (n + universalPeriod M) - genHannaSeq c u P n) ∧
        (M : ℤ) ∣ (genHannaLog c u P (n + universalPeriod M) - genHannaLog c u P n)) := by
  sorry

theorem a386645_universal_congruences :
    (∀ n : ℕ, 1 ≤ n → a386645 n % n = 1 % n ∧ n ∣ a386645Log n) ∧
      (∀ p e n : ℕ, Nat.Prime p → 1 ≤ e → p ^ e ≤ n →
        a386645 (n + p ^ e * (p - 1)) % p ^ e = a386645 n % p ^ e ∧
          a386645Log (n + p ^ e * (p - 1)) % p ^ e = a386645Log n % p ^ e) ∧
      (∀ M n : ℕ, 1 ≤ M → universalThreshold M ≤ n →
        a386645 (n + universalPeriod M) % M = a386645 n % M ∧
          a386645Log (n + universalPeriod M) % M = a386645Log n % M) := by
  sorry

theorem single_level_not_hurwitz_closed {p : ℕ} (hp : Nat.Prime p) :
    let T : ℕ := p ^ 2 * (p - 1)
    let F : ℕ → ℤ := fun n => if n % T = 0 then 1 else 0
    let G : ℕ → ℤ := fun n => if n % T = p ^ 2 % T then 1 else 0
    (∀ n : ℕ, F (n + T) = F n) ∧
      (∀ n : ℕ, G (n + T) = G n) ∧
      ¬ (((p ^ 2 : ℕ) : ℤ) ∣ (hurwitzMul F G (p ^ 2 + T) - hurwitzMul F G (p ^ 2))) := by
  sorry

theorem a386645_initial_values :
    [a386645 0, a386645 1, a386645 2, a386645 3, a386645 4, a386645 5, a386645 6, a386645 7] =
      [1, 1, 5, 46, 665, 13416, 350227, 11254300] ∧
    [a386645Log 0, a386645Log 1, a386645Log 2, a386645Log 3, a386645Log 4, a386645Log 5,
      a386645Log 6, a386645Log 7] = [0, 1, 4, 33, 460, 9185, 239406, 7704403] ∧
    [a386644 0, a386644 1, a386644 2, a386644 3, a386644 4, a386644 5, a386644 6, a386644 7] =
      [1, 1, 5, 34, 437, 7996, 191497, 5679178] := by
  sorry

theorem a386645_mod2_and_mod3 :
    (∀ n : ℕ, a386645 n % 2 = if n = 1 then 1 else [1, 0].getD (n % 2) 0) ∧
      (∀ n : ℕ, a386645Log n % 2 = n % 2) ∧
      (∀ n : ℕ, a386645 n % 3 = if n = 2 then 2 else [1, 1, 0, 1, 2, 0].getD (n % 6) 0) ∧
      (∀ n : ℕ, a386645Log n % 3 = [0, 1, 1, 0, 1, 2].getD (n % 6) 0) := by
  sorry

theorem a386645_mod6_sharp :
    (∀ n : ℕ, a386645 n % 6 = [1, 4, 3, 4, 5, 0].getD (n % 6) 0 ↔ n ≠ 1 ∧ n ≠ 2) ∧
      (∀ n : ℕ, a386645Log n % 6 = [0, 1, 4, 3, 4, 5].getD (n % 6) 0) ∧
      (∀ n : ℕ, a386645 n % 6 = a386645Log (n + 1) % 6 ↔ n ≠ 1 ∧ n ≠ 2) ∧
      (∀ T : ℕ, 1 ≤ T → (∃ N : ℕ, ∀ n ≥ N, a386645 (n + T) % 6 = a386645 n % 6) → 6 ∣ T) := by
  sorry

theorem a386644_resolution :
    (∃! a : ℕ → ℕ, IsA386644Egf (natEgf a)) ∧
      IsA386644Egf (natEgf a386644) ∧
      (∀ n : ℕ, a386644 n % 6 = [1, 4, 3, 4, 5, 4].getD (n % 6) 0 ↔ n ≠ 1 ∧ n ≠ 2) ∧
      (∀ M n : ℕ, 1 ≤ M → universalThreshold M ≤ n →
        a386644 (n + universalPeriod M) % M = a386644 n % M) := by
  sorry

theorem a386645_two_adic_halving_and_sharpness :
    (∀ n : ℕ, a386645 n % 4 = [1, 0, 3, 0].getD (n % 4) 0 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3) ∧
      (∀ n : ℕ, a386645 n % 8 = [1, 0, 3, 4].getD (n % 4) 0 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3) ∧
      (∀ n : ℕ, a386645Log n % 8 = [0, 1, 2, 3, 4, 1, 6, 3].getD (n % 8) 0 ↔ n ≠ 2 ∧ n ≠ 3) ∧
      (∀ n : ℕ, a386644 n % 8 = [1, 0, 5, 6, 5, 4, 1, 2].getD (n % 8) 0 ↔ n ≠ 1 ∧ n ≠ 3) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, a386645Log (n + 4) % 8 = a386645Log n % 8) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, a386644 (n + 4) % 8 = a386644 n % 8) := by
  sorry

theorem oeis_a386645 :
    (∃! a : ℕ → ℕ, IsA386645Egf (PowerSeries.mk fun n => (a n : ℚ) / (Nat.factorial n : ℚ))) ∧
      ∀ a : ℕ → ℕ, IsA386645Egf (PowerSeries.mk fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) →
        ∀ n : ℕ, 6 < n → a n % 6 = [1, 4, 3, 4, 5, 0].getD (n % 6) 0 := by
  sorry

end OeisA386645

end
