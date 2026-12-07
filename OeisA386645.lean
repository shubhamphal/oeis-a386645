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

/-! ### Section 1. Hurwitz Ring Operations and Generalized Hanna E.G.F.s -/

/-- Multiplicative identity of the Hurwitz ring `Int[[[[x]]]]`: `1` at `n = 0` and `0` for `n >=
1`. -/
def hurwitzOne : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

/-- Pointwise addition on Hurwitz coefficient sequences `Nat -> Int`. -/
def hurwitzAdd (f g : ℕ → ℤ) (n : ℕ) : ℤ := f n + g n

/-- Scalar multiplication on Hurwitz coefficient sequences `Nat -> Int`. -/
def hurwitzSmul (c : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ := c * f n

/-- Hurwitz derivative (left shift) `(D f)(n) = f(n + 1)`. -/
def hurwitzDeriv (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1)

/-- Hurwitz (binomial convolution) product
`(f * g)(n) = sum_{k = 0}^n C(n, k) * f(k) * g(n - k)`. -/
def hurwitzMul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * f k * g (n - k)

/-- Iterated Hurwitz power `f^k` in `Int[[[[x]]]]`. -/
def hurwitzPow (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => hurwitzOne
  | k + 1 => hurwitzMul (hurwitzPow f k) f

/-- Degree-`n` prefix table used to construct the Hurwitz multiplicative inverse `hurwitzInv`. -/
def hurwitzInvPrefix (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => hurwitzOne
  | n + 1 =>
    let g := hurwitzInvPrefix f n
    let val := -∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k : ℤ) * g k * f (n + 1 - k)
    fun j => if j = n + 1 then val else g j

/-- Multiplicative inverse in `Int[[[[x]]]]` of any Hurwitz series `f` with `f(0) = 1`. -/
def hurwitzInv (f : ℕ → ℤ) (n : ℕ) : ℤ := hurwitzInvPrefix f n n

/-- Hurwitz logarithm `L` of `f` (`f(0) = 1`), defined by `L(0) = 0` and `L' = f' * f^(-1)`. -/
def hurwitzLog (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => hurwitzMul (hurwitzDeriv f) (hurwitzInv f) n

/-- Hurwitz coefficient sequence of the ordinary polynomial `sum_{j >= 0} P[j] * x^(j + 1)`. -/
def polyHurwitz (P : List ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else (Nat.factorial n : ℤ) * P.getD (n - 1) 0

/-- Ordinary polynomial `sum_{j >= 0} P[j] * X^(j + 1)` viewed inside `PowerSeries Rat`. -/
noncomputable def polyPowerSeries (P : List ℤ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range P.length, PowerSeries.C (P.getD j 0 : ℚ) * PowerSeries.X ^ (j + 1)

/-- Exponential generating function `sum_{n >= 0} f(n) * X^n / n!` of an integer sequence `f`. -/
noncomputable def intEgf (f : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (f n : ℚ) / (Nat.factorial n : ℚ)

/-- Exponential generating function `sum_{n >= 0} a(n) * X^n / n!` of a natural sequence `a`. -/
noncomputable def natEgf (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / (Nat.factorial n : ℚ)

/-- Coupled degree-`n` prefix table of `(genHannaSeq c u P, genHannaLog c u P)`. -/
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

/-- Integer coefficient sequence `a(n)` of the generalized Hanna implicit e.g.f.
`A(x) = sum_{k >= 0} (A(x)^(c * k) + u * log(A(x)) + P(x))^k * x^k / k!`. -/
def genHannaSeq (c : ℕ) (u : ℤ) (P : List ℤ) (n : ℕ) : ℤ :=
  (genHannaPrefix c u P n).1 n

/-- Logarithmic coefficient sequence `l(n) = n! * [x^n] log(A(x))` of `genHannaSeq c u P`. -/
def genHannaLog (c : ℕ) (u : ℤ) (P : List ℤ) (n : ℕ) : ℤ :=
  hurwitzLog (genHannaSeq c u P) n

/-- Generalized implicit e.g.f. predicate over `PowerSeries Rat`:
`A(x) = sum_{k >= 0} (A(x)^(c * k) + u * log(A(x)) + P(x))^k * x^k / k!` with `A(0) = 1`. -/
def IsGenHannaEgf (c : ℕ) (u : ℤ) (P : List ℤ) (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ m : ℕ, PowerSeries.coeff m A =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k)
          ((A ^ (c * k) + PowerSeries.C (u : ℚ) * PowerSeries.logOf A + polyPowerSeries P) ^ k) /
            (Nat.factorial k : ℚ)

/-- Defining implicit e.g.f. predicate for OEIS A386645 (Paul D. Hanna, Aug 08 2025):
`A(x) = sum_{k >= 0} (A(x)^k + log(A(x)))^k * x^k / k!` with `A(0) = 1`. -/
def IsA386645Egf (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ m : ℕ, PowerSeries.coeff m A =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k) ((A ^ k + PowerSeries.logOf A) ^ k) / (Nat.factorial k : ℚ)

/-- Companion defining implicit e.g.f. predicate for OEIS A386644 (Paul D. Hanna, Aug 08 2025):
`A(x) = sum_{k >= 0} (A(x)^k + x)^k * x^k / k!` with `A(0) = 1`. -/
def IsA386644Egf (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ m : ℕ, PowerSeries.coeff m A =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k) ((A ^ k + PowerSeries.X) ^ k) / (Nat.factorial k : ℚ)

/-- The OEIS A386645 sequence `a(n)` as natural numbers
(via `Int.toNat` of `genHannaSeq 1 1 []`). -/
def a386645 (n : ℕ) : ℕ := (genHannaSeq 1 1 [] n).toNat

/-- The logarithmic sequence `l(n) = n! * [x^n] log(A(x))` of OEIS A386645 as natural numbers. -/
def a386645Log (n : ℕ) : ℕ := (genHannaLog 1 1 [] n).toNat

/-- The companion OEIS A386644 sequence `a_44(n)` as natural numbers. -/
def a386644 (n : ℕ) : ℕ := (genHannaSeq 1 0 [1] n).toNat

/-! #### Basic Hurwitz Ring Identities -/

private theorem hurwitzMul_zero (f g : ℕ → ℤ) : hurwitzMul f g 0 = f 0 * g 0 := by
  simp [hurwitzMul]

private theorem hurwitzPow_zero_at (f : ℕ → ℤ) (k : ℕ) : hurwitzPow f k 0 = f 0 ^ k := by
  induction k with
  | zero => simp [hurwitzPow, hurwitzOne]
  | succ k ih => simp [hurwitzPow, hurwitzMul_zero, ih, pow_succ]

private theorem hurwitzOne_mul (f : ℕ → ℤ) (n : ℕ) : hurwitzMul hurwitzOne f n = f n := by
  unfold hurwitzMul
  rw [Finset.sum_eq_single 0]
  · simp [hurwitzOne]
  · intro k _ hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => simp [hurwitzOne]
  · simp

private theorem hurwitzMul_one (f : ℕ → ℤ) (n : ℕ) : hurwitzMul f hurwitzOne n = f n := by
  unfold hurwitzMul
  rw [Finset.sum_eq_single n]
  · simp [hurwitzOne]
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
    have hsub : n - k = t + 1 := by omega
    simp [hsub, hurwitzOne]
  · simp

private theorem hurwitzMul_comm (f g : ℕ → ℤ) (n : ℕ) :
    hurwitzMul f g n = hurwitzMul g f n := by
  unfold hurwitzMul
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.sub_sub_self hle, Nat.choose_symm hle]
  ring

private theorem hurwitzMul_add (f g h : ℕ → ℤ) (n : ℕ) :
    hurwitzMul f (hurwitzAdd g h) n = hurwitzMul f g n + hurwitzMul f h n := by
  simp only [hurwitzMul, hurwitzAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem hurwitzAdd_mul (f g h : ℕ → ℤ) (n : ℕ) :
    hurwitzMul (hurwitzAdd f g) h n = hurwitzMul f h n + hurwitzMul g h n := by
  simp only [hurwitzMul, hurwitzAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem hurwitzMul_congr {f₁ f₂ g₁ g₂ : ℕ → ℤ} {n : ℕ}
    (hf : ∀ k ≤ n, f₁ k = f₂ k) (hg : ∀ k ≤ n, g₁ k = g₂ k) :
    hurwitzMul f₁ g₁ n = hurwitzMul f₂ g₂ n := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hf k hle, hg (n - k) (Nat.sub_le n k)]

private theorem hurwitzPow_congr {f₁ f₂ : ℕ → ℤ} {n : ℕ}
    (hf : ∀ j ≤ n, f₁ j = f₂ j) (k : ℕ) :
    ∀ m ≤ n, hurwitzPow f₁ k m = hurwitzPow f₂ k m := by
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    exact hurwitzMul_congr (fun j hj => ih j (le_trans hj hm)) (fun j hj => hf j (le_trans hj hm))

private theorem hurwitzInvPrefix_stable (f : ℕ → ℤ) :
    ∀ {m n j : ℕ}, j ≤ m → m ≤ n → hurwitzInvPrefix f n j = hurwitzInvPrefix f m j := by
  intro m n
  induction n with
  | zero =>
    intro j _ hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; rfl
  | succ n ih =>
    intro j hj hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hne : j ≠ n + 1 := by omega
      simp [hurwitzInvPrefix, hne, ih hj hle]

private theorem hurwitzInv_zero (f : ℕ → ℤ) : hurwitzInv f 0 = 1 := rfl

private theorem hurwitzInv_succ (f : ℕ → ℤ) (n : ℕ) :
    hurwitzInv f (n + 1) =
      -∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k : ℤ) * hurwitzInv f k * f (n + 1 - k) := by
  simp only [hurwitzInv, hurwitzInvPrefix, ↓reduceIte, neg_inj]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hurwitzInvPrefix_stable f le_rfl hle]

private theorem hurwitzInv_mul (f : ℕ → ℤ) (hf : f 0 = 1) (n : ℕ) :
    hurwitzMul (hurwitzInv f) f n = hurwitzOne n := by
  cases n with
  | zero => simp [hurwitzMul, hurwitzInv_zero, hf, hurwitzOne]
  | succ n =>
    simp only [hurwitzMul, hurwitzOne]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, hf, hurwitzInv_succ]
    ring

private theorem hurwitzMul_inv (f : ℕ → ℤ) (hf : f 0 = 1) (n : ℕ) :
    hurwitzMul f (hurwitzInv f) n = hurwitzOne n := by
  rw [hurwitzMul_comm, hurwitzInv_mul f hf]

private theorem hurwitzInv_congr {f₁ f₂ : ℕ → ℤ} {n : ℕ} (hf : ∀ j ≤ n, f₁ j = f₂ j) :
    ∀ m ≤ n, hurwitzInv f₁ m = hurwitzInv f₂ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero => rfl
    | succ m =>
      rw [hurwitzInv_succ, hurwitzInv_succ, neg_inj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih k (Nat.lt_succ_of_le hkl) (by omega), hf (m + 1 - k) (by omega)]

private theorem hurwitzLog_congr {f₁ f₂ : ℕ → ℤ} {n : ℕ} (hf : ∀ j ≤ n, f₁ j = f₂ j) :
    ∀ m ≤ n, hurwitzLog f₁ m = hurwitzLog f₂ m := by
  intro m hm
  cases m with
  | zero => rfl
  | succ m =>
    simp only [hurwitzLog]
    refine hurwitzMul_congr (fun j hj => hf (j + 1) (by omega)) ?_
    exact fun j hj => hurwitzInv_congr (fun i hi => hf i (by omega)) j hj

private theorem hurwitzDeriv_mul (f g : ℕ → ℤ) (n : ℕ) :
    hurwitzDeriv (hurwitzMul f g) n =
      hurwitzMul (hurwitzDeriv f) g n + hurwitzMul f (hurwitzDeriv g) n := by
  simp only [hurwitzDeriv, hurwitzMul]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℤ) * f (k + 1) * g (n - k) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * f (k + 1) * g (n - k) +
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℤ) * f (k + 1) * g (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hsub :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * f k * g (n - k + 1) =
        f 0 * g (n + 1) +
          ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℤ) * f (k + 1) * g (n - (k + 1) + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    ring
  have htail :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℤ) * f (k + 1) * g (n - k) =
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℤ) * f (k + 1) * g (n - (k + 1) + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < n := Finset.mem_range.mp hk
    have heq : n - (k + 1) + 1 = n - k := by omega
    rw [heq]
  have hsub2 :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℤ) * f (k + 1) * g (n + 1 - (k + 1))
        = ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℤ) * f (k + 1) * g (n - k) := by
    simp only [Nat.succ_sub_succ_eq_sub]
  rw [hsub2, hsplit, htail, hsub]
  ring

/-! #### Bridge Between `Int[[[[x]]]]` and `PowerSeries Rat` -/

private theorem coeff_intEgf (f : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (intEgf f) = (f n : ℚ) / (Nat.factorial n : ℚ) :=
  PowerSeries.coeff_mk n _

private theorem constantCoeff_intEgf (f : ℕ → ℤ) :
    PowerSeries.constantCoeff (intEgf f) = (f 0 : ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_intEgf]
  simp

private theorem intEgf_one : intEgf hurwitzOne = 1 := by
  ext n
  rw [coeff_intEgf, PowerSeries.coeff_one]
  cases n with
  | zero => simp [hurwitzOne]
  | succ n => simp [hurwitzOne]

private theorem intEgf_add (f g : ℕ → ℤ) :
    intEgf (hurwitzAdd f g) = intEgf f + intEgf g := by
  ext n
  simp [coeff_intEgf, hurwitzAdd, add_div]

private theorem sum_div_rat {α : Type*} (s : Finset α) (f : α → ℚ) (d : ℚ) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by
  simp [div_eq_mul_inv, Finset.sum_mul]

private theorem intEgf_smul (c : ℤ) (f : ℕ → ℤ) :
    intEgf (hurwitzSmul c f) = PowerSeries.C (c : ℚ) * intEgf f := by
  ext n
  rw [PowerSeries.coeff_C_mul]
  simp [coeff_intEgf, hurwitzSmul, mul_div_assoc]

private theorem intEgf_mul (f g : ℕ → ℤ) :
    intEgf (hurwitzMul f g) = intEgf f * intEgf g := by
  ext n
  rw [coeff_intEgf, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [hurwitzMul, coeff_intEgf, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_div_rat]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
      (Nat.factorial n : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp
  rw [← hch]
  ring

private theorem intEgf_pow (f : ℕ → ℤ) (k : ℕ) :
    intEgf (hurwitzPow f k) = intEgf f ^ k := by
  induction k with
  | zero => simp [hurwitzPow, intEgf_one]
  | succ k ih => simp [hurwitzPow, intEgf_mul, ih, pow_succ]

private theorem intEgf_inj {f g : ℕ → ℤ} (h : intEgf f = intEgf g) : f = g := by
  funext n
  have hc := congrArg (PowerSeries.coeff n) h
  simp only [coeff_intEgf] at hc
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (f n : ℚ) = (g n : ℚ) := (div_left_inj' hfn).mp hc
  exact_mod_cast hq

private theorem hurwitzMul_assoc (f g h : ℕ → ℤ) (n : ℕ) :
    hurwitzMul (hurwitzMul f g) h n = hurwitzMul f (hurwitzMul g h) n := by
  have heq : intEgf (hurwitzMul (hurwitzMul f g) h) = intEgf (hurwitzMul f (hurwitzMul g h)) := by
    simp [intEgf_mul, mul_assoc]
  exact congrFun (intEgf_inj heq) n

private theorem hurwitzDeriv_pow (f : ℕ → ℤ) :
    ∀ k n : ℕ, hurwitzDeriv (hurwitzPow f (k + 1)) n =
      ((k + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzDeriv f) (hurwitzPow f k) n := by
  intro k
  induction k with
  | zero =>
    intro n
    simp [hurwitzPow, hurwitzDeriv, hurwitzOne_mul, hurwitzMul_one]
  | succ k ih =>
    intro n
    change hurwitzDeriv (hurwitzMul (hurwitzPow f (k + 1)) f) n = _
    rw [hurwitzDeriv_mul]
    have hassoc : hurwitzMul (fun m => ((k + 1 : ℕ) : ℤ) *
        hurwitzMul (hurwitzDeriv f) (hurwitzPow f k) m) f n =
        ((k + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzDeriv f) (hurwitzMul (hurwitzPow f k) f) n := by
      have h1 : hurwitzMul (fun m => ((k + 1 : ℕ) : ℤ) *
          hurwitzMul (hurwitzDeriv f) (hurwitzPow f k) m) f n =
          ((k + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzMul (hurwitzDeriv f) (hurwitzPow f k)) f n := by
        simp only [hurwitzMul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hurwitzMul_assoc]
    have hstep : hurwitzMul (hurwitzDeriv (hurwitzPow f (k + 1))) f n =
        ((k + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzDeriv f) (hurwitzPow f (k + 1)) n := by
      change _ = ((k + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzDeriv f) (hurwitzMul (hurwitzPow f k) f) n
      rw [← hassoc]
      exact hurwitzMul_congr (fun j _ => ih j) (fun _ _ => rfl)
    calc hurwitzMul (hurwitzDeriv (hurwitzPow f (k + 1))) f n +
          hurwitzMul (hurwitzPow f (k + 1)) (hurwitzDeriv f) n
        = ((k + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzDeriv f) (hurwitzPow f (k + 1)) n +
          hurwitzMul (hurwitzDeriv f) (hurwitzPow f (k + 1)) n := by
            rw [← hstep, hurwitzMul_comm (hurwitzPow f (k + 1)) (hurwitzDeriv f)]
      _ = ((k + 1 + 1 : ℕ) : ℤ) * hurwitzMul (hurwitzDeriv f) (hurwitzPow f (k + 1)) n := by
            push_cast; ring

private theorem intEgf_deriv (f : ℕ → ℤ) :
    (PowerSeries.derivative (R := ℚ)) (intEgf f) = intEgf (hurwitzDeriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_intEgf, coeff_intEgf, hurwitzDeriv, Nat.factorial_succ]
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp

private theorem intEgf_poly (P : List ℤ) : intEgf (polyHurwitz P) = polyPowerSeries P := by
  ext n
  rw [coeff_intEgf, polyPowerSeries, map_sum]
  cases n with
  | zero =>
    simp [polyHurwitz]
  | succ m =>
    have hfn : (Nat.factorial (m + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    simp only [polyHurwitz, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.cast_mul,
      Int.cast_natCast, mul_div_cancel_left₀ _ hfn, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    by_cases hm : m < P.length
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        rw [if_neg (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
    · have hzero : P.getD m 0 = 0 := List.getD_eq_default P 0 (not_lt.mp hm)
      rw [hzero, Int.cast_zero, eq_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < P.length := Finset.mem_range.mp hj
      rw [if_neg (by omega), mul_zero]

private theorem one_add_X_mul_derivative_log :
    (1 + PowerSeries.X : PowerSeries ℚ) * (PowerSeries.derivative (R := ℚ)) (PowerSeries.log ℚ) = 1 := by
  have hgeom : (PowerSeries.derivative (R := ℚ)) (PowerSeries.log ℚ) =
      PowerSeries.mk fun n => (-1 : ℚ) ^ n := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_log, PowerSeries.coeff_mk]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [pow_succ (-1 : ℚ) (n + 1), pow_succ (-1 : ℚ) n, mul_neg, mul_one, mul_neg, mul_one,
      neg_neg, ← Nat.cast_add_one, div_mul_cancel₀ _ hn1]
  rw [hgeom]
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero m), pow_succ]
    ring

private theorem intEgf_log (f : ℕ → ℤ) (hf : f 0 = 1) :
    PowerSeries.logOf (intEgf f) = intEgf (hurwitzLog f) := by
  have hcf : PowerSeries.constantCoeff (intEgf f) = 1 := by simp [constantCoeff_intEgf, hf]
  have hsub0 : PowerSeries.constantCoeff (intEgf f - 1) = 0 := by simp [hcf]
  have hhs : PowerSeries.HasSubst (intEgf f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hsub0
  have h1X : PowerSeries.subst (intEgf f - 1) (1 + PowerSeries.X : PowerSeries ℚ) = intEgf f := by
    rw [PowerSeries.subst_add hhs, PowerSeries.subst_X hhs,
      show (1 : PowerSeries ℚ) = PowerSeries.C 1 from (map_one _).symm, PowerSeries.subst_C]
    change (1 : PowerSeries ℚ) + (intEgf f - 1) = intEgf f
    ring
  have hdlhs : intEgf f * (PowerSeries.derivative (R := ℚ)) (PowerSeries.logOf (intEgf f)) =
      (PowerSeries.derivative (R := ℚ)) (intEgf f) := by
    have hprod : intEgf f *
        PowerSeries.subst (intEgf f - 1) ((PowerSeries.derivative (R := ℚ)) (PowerSeries.log ℚ)) = 1 := by
      conv_lhs => arg 1; rw [← h1X]
      rw [← PowerSeries.subst_mul hhs, one_add_X_mul_derivative_log,
        show (1 : PowerSeries ℚ) = PowerSeries.C 1 from (map_one _).symm, PowerSeries.subst_C]
      rfl
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hhs, ← mul_assoc, hprod, one_mul,
      map_sub, PowerSeries.derivative_one, sub_zero]
  have hinv : intEgf (hurwitzInv f) * intEgf f = 1 := by
    rw [← intEgf_mul, ← intEgf_one]
    exact congrArg intEgf (funext (hurwitzInv_mul f hf))
  have hdlog : hurwitzDeriv (hurwitzLog f) = hurwitzMul (hurwitzDeriv f) (hurwitzInv f) := rfl
  have hdrhs : intEgf f * (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzLog f)) =
      (PowerSeries.derivative (R := ℚ)) (intEgf f) := by
    rw [intEgf_deriv, intEgf_deriv, hdlog, intEgf_mul]
    calc intEgf f * (intEgf (hurwitzDeriv f) * intEgf (hurwitzInv f))
        = intEgf (hurwitzDeriv f) * (intEgf (hurwitzInv f) * intEgf f) := by ring
      _ = intEgf (hurwitzDeriv f) := by rw [hinv, mul_one]
  refine PowerSeries.derivative.ext ?_ ?_
  · calc (PowerSeries.derivative (R := ℚ)) (PowerSeries.logOf (intEgf f))
        = intEgf (hurwitzInv f) * intEgf f *
            (PowerSeries.derivative (R := ℚ)) (PowerSeries.logOf (intEgf f)) := by rw [hinv, one_mul]
      _ = intEgf (hurwitzInv f) * (intEgf f *
            (PowerSeries.derivative (R := ℚ)) (PowerSeries.logOf (intEgf f))) := by ring
      _ = intEgf (hurwitzInv f) * (intEgf f *
            (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzLog f))) := by rw [hdlhs, hdrhs]
      _ = intEgf (hurwitzInv f) * intEgf f *
            (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzLog f)) := by ring
      _ = (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzLog f)) := by rw [hinv, one_mul]
  · rw [PowerSeries.constantCoeff_logOf hcf, constantCoeff_intEgf]
    simp [hurwitzLog]

private theorem intEgf_exp_log (f : ℕ → ℤ) (hf : f 0 = 1) :
    PowerSeries.subst (intEgf (hurwitzLog f)) (PowerSeries.exp ℚ) = intEgf f := by
  set L := intEgf (hurwitzLog f)
  have hcL : PowerSeries.constantCoeff L = 0 := by simp [L, constantCoeff_intEgf, hurwitzLog]
  have hhs : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hcL
  set E := PowerSeries.subst L (PowerSeries.exp ℚ)
  have hdE : (PowerSeries.derivative (R := ℚ)) E = E * (PowerSeries.derivative (R := ℚ)) L := by
    simp [E, PowerSeries.derivative_subst hhs, PowerSeries.derivative_exp]
  have hinv : intEgf f * intEgf (hurwitzInv f) = 1 := by
    rw [← intEgf_mul, ← intEgf_one]
    exact congrArg intEgf (funext (hurwitzMul_inv f hf))
  have hdL : (PowerSeries.derivative (R := ℚ)) L =
      (PowerSeries.derivative (R := ℚ)) (intEgf f) * intEgf (hurwitzInv f) := by
    simp only [L, intEgf_deriv]
    rw [← intEgf_mul]; rfl
  have hdProd : (PowerSeries.derivative (R := ℚ)) (intEgf f * intEgf (hurwitzInv f)) = 0 := by
    rw [hinv, PowerSeries.derivative_one]
  rw [Derivation.leibniz] at hdProd
  have hdInv : intEgf f * (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzInv f)) =
      -(intEgf (hurwitzInv f) * (PowerSeries.derivative (R := ℚ)) (intEgf f)) := by
    change intEgf f * (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzInv f)) +
      intEgf (hurwitzInv f) * (PowerSeries.derivative (R := ℚ)) (intEgf f) = 0 at hdProd
    exact eq_neg_of_add_eq_zero_left hdProd
  have hdEI : (PowerSeries.derivative (R := ℚ)) (E * intEgf (hurwitzInv f)) = 0 := by
    rw [Derivation.leibniz]
    change E * (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzInv f)) +
      intEgf (hurwitzInv f) * (PowerSeries.derivative (R := ℚ)) E = 0
    have hmulI : (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzInv f)) =
        -(intEgf (hurwitzInv f) * (PowerSeries.derivative (R := ℚ)) L) := by
      calc (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzInv f))
          = intEgf (hurwitzInv f) * (intEgf f *
              (PowerSeries.derivative (R := ℚ)) (intEgf (hurwitzInv f))) := by
              rw [← mul_assoc, mul_comm (intEgf (hurwitzInv f)), hinv, one_mul]
        _ = intEgf (hurwitzInv f) *
              (-(intEgf (hurwitzInv f) * (PowerSeries.derivative (R := ℚ)) (intEgf f))) := by rw [hdInv]
        _ = -(intEgf (hurwitzInv f) * (PowerSeries.derivative (R := ℚ)) L) := by rw [hdL]; ring
    rw [hmulI, hdE]; ring
  have hEI : E * intEgf (hurwitzInv f) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [hdEI, PowerSeries.derivative_one]
    · have hcE : PowerSeries.constantCoeff E = 1 := by
        dsimp only [E]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hhs,
          finsum_eq_single _ 0]
        · simp
        · intro d hd
          rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨r, rfl⟩
          simp [PowerSeries.coeff_zero_eq_constantCoeff, pow_succ, hcL]
      rw [map_mul, map_one, hcE, constantCoeff_intEgf, hurwitzInv_zero, Int.cast_one, mul_one]
  calc E = E * (intEgf (hurwitzInv f) * intEgf f) := by
        rw [mul_comm (intEgf (hurwitzInv f)), hinv, mul_one]
    _ = E * intEgf (hurwitzInv f) * intEgf f := by ring
    _ = intEgf f := by rw [hEI, one_mul]

private theorem hurwitzLog_mul_self (f : ℕ → ℤ) (hf : f 0 = 1) (n : ℕ) :
    hurwitzLog f (n + 1) =
      f (n + 1) - ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℤ) * hurwitzLog f (j + 1) * f (n - j) := by
  have h1 : hurwitzMul (hurwitzDeriv (hurwitzLog f)) f n = hurwitzDeriv f n := by
    have he : intEgf (hurwitzMul (hurwitzDeriv (hurwitzLog f)) f) = intEgf (hurwitzDeriv f) := by
      change intEgf (hurwitzMul (hurwitzMul (hurwitzDeriv f) (hurwitzInv f)) f) = _
      simp only [intEgf_mul, mul_assoc]
      have hinv : intEgf (hurwitzInv f) * intEgf f = 1 := by
        rw [← intEgf_mul, ← intEgf_one]
        exact congrArg intEgf (funext (hurwitzInv_mul f hf))
      rw [hinv, mul_one]
    exact congrFun (intEgf_inj he) n
  unfold hurwitzMul hurwitzDeriv at h1
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, hf] at h1
  change (∑ x ∈ Finset.range n, (Nat.choose n x : ℤ) * hurwitzLog f (x + 1) * f (n - x)) +
    (1 : ℤ) * hurwitzLog f (n + 1) * 1 = f (n + 1) at h1
  linarith

/-! #### Recurrence and Uniqueness of `genHannaSeq` and `IsGenHannaEgf` -/

private theorem genHannaPrefix_stable (c : ℕ) (u : ℤ) (P : List ℤ) :
    ∀ {m n j : ℕ}, j ≤ m → m ≤ n →
      (genHannaPrefix c u P n).1 j = (genHannaPrefix c u P m).1 j ∧
        (genHannaPrefix c u P n).2 j = (genHannaPrefix c u P m).2 j := by
  intro m n
  induction n with
  | zero =>
    intro j _ hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro j hj hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hne : j ≠ n + 1 := by omega
      simp only [genHannaPrefix, hne, ↓reduceIte]
      exact ih hj hle

private theorem genHannaSeq_zero (c : ℕ) (u : ℤ) (P : List ℤ) :
    genHannaSeq c u P 0 = 1 := rfl

private theorem genHannaPrefix_snd_eq_log (c : ℕ) (u : ℤ) (P : List ℤ) :
    ∀ n : ℕ, (genHannaPrefix c u P n).2 n = genHannaLog c u P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [genHannaLog, hurwitzLog_mul_self _ (genHannaSeq_zero c u P)]
      have ha : genHannaSeq c u P (m + 1) = (genHannaPrefix c u P (m + 1)).1 (m + 1) := rfl
      rw [ha]
      simp only [genHannaPrefix, ↓reduceIte, sub_right_inj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have h1 := (genHannaPrefix_stable c u P le_rfl (show j + 1 ≤ m by omega)).2
      have h2 := (genHannaPrefix_stable c u P le_rfl (show m - j ≤ m by omega)).1
      rw [h1, ih (j + 1) (by omega), genHannaLog, h2]
      rfl

private def genHannaBranch (c : ℕ) (u : ℤ) (P : List ℤ) (k : ℕ) : ℕ → ℤ :=
  hurwitzPow
    (hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq c u P) (c * k))
      (hurwitzSmul u (genHannaLog c u P))) (polyHurwitz P)) k

private theorem genHannaBranch_zero (c : ℕ) (u : ℤ) (P : List ℤ) (k : ℕ) :
    genHannaBranch c u P k 0 = 1 := by
  rw [genHannaBranch, hurwitzPow_zero_at]
  simp [hurwitzAdd, hurwitzSmul, hurwitzPow_zero_at, genHannaSeq_zero, genHannaLog, hurwitzLog,
    polyHurwitz]

private theorem genHannaSeq_rec (c : ℕ) (u : ℤ) (P : List ℤ) (m : ℕ) :
    genHannaSeq c u P m =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * genHannaBranch c u P k (m - k) := by
  cases m with
  | zero => simp [genHannaSeq_zero, genHannaBranch_zero]
  | succ n =>
    have h0 : Finset.range (n + 1 + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    have hz : (Nat.choose (n + 1) 0 : ℤ) * genHannaBranch c u P 0 (n + 1 - 0) = 0 := by
      simp [genHannaBranch, hurwitzPow, hurwitzOne]
    rw [hz, zero_add]
    change (genHannaPrefix c u P (n + 1)).1 (n + 1) = _
    simp only [genHannaPrefix, ↓reduceIte]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : n + 1 - k ≤ n := by omega
    congr 1
    refine hurwitzPow_congr (fun j hj => ?_) k (n + 1 - k) le_rfl
    have hjn : j ≤ n := le_trans hj hsub
    simp only [hurwitzAdd, hurwitzSmul]
    congr 2
    · refine hurwitzPow_congr (fun i hi => ?_) (c * k) j le_rfl
      have hin : i ≤ n := le_trans hi hjn
      exact (genHannaPrefix_stable c u P le_rfl hin).1
    · congr 1
      rw [(genHannaPrefix_stable c u P le_rfl hjn).2, genHannaPrefix_snd_eq_log]

private theorem genHannaSeq_one (c : ℕ) (u : ℤ) (P : List ℤ) :
    genHannaSeq c u P 1 = 1 := by
  rw [genHannaSeq_rec, Finset.sum_range_succ, Finset.sum_range_one]
  rw [genHannaBranch_zero]; simp [genHannaBranch, hurwitzPow, hurwitzOne]

private theorem genHannaLog_one (c : ℕ) (u : ℤ) (P : List ℤ) :
    genHannaLog c u P 1 = 1 := by
  rw [genHannaLog, hurwitzLog_mul_self _ (genHannaSeq_zero c u P), genHannaSeq_one]
  simp

private theorem intEgf_isGenHannaEgf (c : ℕ) (u : ℤ) (P : List ℤ) :
    IsGenHannaEgf c u P (intEgf (genHannaSeq c u P)) := by
  refine ⟨by simp [constantCoeff_intEgf, genHannaSeq_zero], fun m => ?_⟩
  rw [coeff_intEgf, genHannaSeq_rec, Int.cast_sum, sum_div_rat]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbr : intEgf (genHannaBranch c u P k) =
      (intEgf (genHannaSeq c u P) ^ (c * k) +
        PowerSeries.C (u : ℚ) * PowerSeries.logOf (intEgf (genHannaSeq c u P)) +
        polyPowerSeries P) ^ k := by
    rw [intEgf_log _ (genHannaSeq_zero c u P)]
    simp only [genHannaBranch, intEgf_pow, intEgf_add, intEgf_smul, intEgf_poly]
    rfl
  rw [← hbr, coeff_intEgf]
  have hch : (Nat.choose m k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (m - k) : ℚ) =
      (Nat.factorial m : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfm : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfmk : (Nat.factorial (m - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  push_cast
  field_simp
  rw [← hch]; ring

private theorem coeff_pow_congr {A₁ A₂ : PowerSeries ℚ} {n : ℕ}
    (h : ∀ j ≤ n, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂) :
    ∀ k m : ℕ, m ≤ n → PowerSeries.coeff m (A₁ ^ k) = PowerSeries.coeff m (A₂ ^ k) := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

private theorem coeff_logOf_congr {A₁ A₂ : PowerSeries ℚ} {n : ℕ}
    (hc₁ : PowerSeries.constantCoeff A₁ = 1) (hc₂ : PowerSeries.constantCoeff A₂ = 1)
    (h : ∀ j ≤ n, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂) :
    ∀ m ≤ n, PowerSeries.coeff m (PowerSeries.logOf A₁) =
      PowerSeries.coeff m (PowerSeries.logOf A₂) := by
  intro m hm
  have hs₁ : PowerSeries.HasSubst (A₁ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hc₁])
  have hs₂ : PowerSeries.HasSubst (A₂ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hc₂])
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, PowerSeries.coeff_subst' hs₁,
    PowerSeries.coeff_subst' hs₂]
  refine finsum_congr fun d => ?_
  congr 1
  refine coeff_pow_congr (fun j hj => ?_) d m le_rfl
  simp [h j (le_trans hj hm)]

/-- Existence, uniqueness, and Hurwitz integrality of the solution `A : PowerSeries Rat` to the
generalized Hanna implicit equation `IsGenHannaEgf c u P A`. -/
theorem existsUnique_genHannaEgf (c : ℕ) (u : ℤ) (P : List ℤ) :
    ∃! A : PowerSeries ℚ, IsGenHannaEgf c u P A := by
  refine ⟨intEgf (genHannaSeq c u P), intEgf_isGenHannaEgf c u P, fun A hA => ?_⟩
  have hB := intEgf_isGenHannaEgf c u P
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA.1, hB.1]
    | succ n =>
      rw [hA.2 (n + 1), hB.2 (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      cases k with
      | zero => simp
      | succ r =>
        have hsub : n + 1 - (r + 1) ≤ n := by omega
        have hprev : ∀ j ≤ n, PowerSeries.coeff j A =
            PowerSeries.coeff j (intEgf (genHannaSeq c u P)) :=
          fun j hj => ih j (Nat.lt_succ_of_le hj)
        have hlog := coeff_logOf_congr hA.1 hB.1 hprev
        congr 1
        refine coeff_pow_congr (fun j hj => ?_) (r + 1) (n + 1 - (r + 1)) le_rfl
        have hjn : j ≤ n := le_trans hj hsub
        simp only [map_add, PowerSeries.coeff_C_mul]
        rw [coeff_pow_congr hprev (c * (r + 1)) j hjn, hlog j hjn]

private theorem isA386645Egf_iff_gen (A : PowerSeries ℚ) :
    IsA386645Egf A ↔ IsGenHannaEgf 1 1 [] A := by
  simp [IsA386645Egf, IsGenHannaEgf, polyPowerSeries]

private theorem isA386644Egf_iff_gen (A : PowerSeries ℚ) :
    IsA386644Egf A ↔ IsGenHannaEgf 1 0 [1] A := by
  simp [IsA386644Egf, IsGenHannaEgf, polyPowerSeries]

private theorem coeff_subst_exp_mul_X (G : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (G * PowerSeries.X) (PowerSeries.exp ℚ)) =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff n ((G * PowerSeries.X) ^ j) / (Nat.factorial j : ℚ) := by
  have hhs : PowerSeries.HasSubst (G * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hhs,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_exp]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro j hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hgt : n < j := by omega
    have hz : PowerSeries.coeff n ((G * PowerSeries.X) ^ j) = 0 := by
      rw [mul_pow, PowerSeries.coeff_mul_X_pow']
      simp [not_le.mpr hgt]
    exact Function.mem_support.mp hj (by simp [hz])

/-- Equivalence of Paul D. Hanna's two defining formulas for OEIS A386645:
`A(x) = sum_{k >= 0} (A(x)^k + log(A(x)))^k * x^k / k!` is equivalent coefficientwise to
`A(x) = sum_{s >= 0} A(x)^(s^2) * exp(x * A(x)^s * log(A(x))) * x^s / s!`. -/
theorem isA386645Egf_iff_expFormula (A : PowerSeries ℚ) :
    IsA386645Egf A ↔
      PowerSeries.constantCoeff A = 1 ∧
        ∀ m : ℕ, PowerSeries.coeff m A =
          ∑ s ∈ Finset.range (m + 1),
            PowerSeries.coeff (m - s)
              (A ^ (s ^ 2) *
                PowerSeries.subst (PowerSeries.logOf A * A ^ s * PowerSeries.X)
                  (PowerSeries.exp ℚ)) / (Nat.factorial s : ℚ) := by
  suffices hsum : ∀ (q p : PowerSeries ℚ) (m : ℕ),
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k) ((q ^ k + p) ^ k) / (Nat.factorial k : ℚ) =
      ∑ s ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - s)
          (q ^ (s ^ 2) * PowerSeries.subst (p * q ^ s * PowerSeries.X) (PowerSeries.exp ℚ)) /
            (Nat.factorial s : ℚ) by
    simp only [IsA386645Egf, hsum]
  intro q p m
  have hlhs' :
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - k) ((q ^ k + p) ^ k) / (Nat.factorial k : ℚ) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff (m - k) (q ^ (k * (k - j)) * p ^ j) /
          ((Nat.factorial (k - j) : ℚ) * (Nat.factorial j : ℚ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm (q ^ k) p, add_pow, map_sum, sum_div_rat]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (Nat.choose k j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial (k - j) : ℚ) =
        (Nat.factorial k : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfkj : (Nat.factorial (k - j) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hterm : p ^ j * (q ^ k) ^ (k - j) * (Nat.choose k j : PowerSeries ℚ) =
        PowerSeries.C (Nat.choose k j : ℚ) * (q ^ (k * (k - j)) * p ^ j) := by
      rw [← pow_mul, map_natCast]; ring
    rw [hterm, PowerSeries.coeff_C_mul]
    field_simp
    rw [← hch]; ring
  rw [hlhs', Finset.sum_sigma']
  symm
  have hrhs :
      ∑ s ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - s)
          (q ^ (s ^ 2) * PowerSeries.subst (p * q ^ s * PowerSeries.X) (PowerSeries.exp ℚ)) /
            (Nat.factorial s : ℚ) =
      ∑ s ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - s + 1),
        PowerSeries.coeff (m - s - j) (q ^ ((s + j) * s) * p ^ j) /
          ((Nat.factorial s : ℚ) * (Nat.factorial j : ℚ)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hexp : PowerSeries.coeff (m - s)
        (q ^ (s ^ 2) * PowerSeries.subst (p * q ^ s * PowerSeries.X) (PowerSeries.exp ℚ)) =
        ∑ j ∈ Finset.range (m - s + 1),
          PowerSeries.coeff (m - s - j) (q ^ ((s + j) * s) * p ^ j) / (Nat.factorial j : ℚ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_subst_exp_mul_X, Finset.mul_sum]
      calc ∑ y ∈ Finset.range (m - s + 1), ∑ x ∈ Finset.range (m - s - y + 1),
              PowerSeries.coeff y (q ^ (s ^ 2)) *
                (PowerSeries.coeff (m - s - y) ((p * q ^ s * PowerSeries.X) ^ x) /
                  (Nat.factorial x : ℚ))
          = ∑ j ∈ Finset.range (m - s + 1), ∑ y ∈ Finset.range (m - s + 1),
              PowerSeries.coeff y (q ^ (s ^ 2)) *
                PowerSeries.coeff (m - s - y) ((p * q ^ s * PowerSeries.X) ^ j) /
                  (Nat.factorial j : ℚ) := by
              rw [← Finset.sum_comm]
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyl : y ≤ m - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
              have hsub : Finset.range (m - s - y + 1) ⊆ Finset.range (m - s + 1) :=
                Finset.range_mono (by omega)
              rw [Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun j _ => ?_; ring
              · intro j _ hj
                have hgt : m - s - y < j := not_lt.mp fun h => hj (Finset.mem_range.mpr h)
                rw [mul_pow, PowerSeries.coeff_mul_X_pow']
                simp [not_le.mpr hgt]
        _ = ∑ j ∈ Finset.range (m - s + 1),
              PowerSeries.coeff (m - s) (q ^ (s ^ 2) * (p * q ^ s * PowerSeries.X) ^ j) /
                (Nat.factorial j : ℚ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← sum_div_rat, PowerSeries.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ = ∑ j ∈ Finset.range (m - s + 1),
              PowerSeries.coeff (m - s - j) (q ^ ((s + j) * s) * p ^ j) /
                (Nat.factorial j : ℚ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjl : j ≤ m - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have halg : q ^ (s ^ 2) * (p * q ^ s * PowerSeries.X) ^ j =
                  q ^ ((s + j) * s) * p ^ j * PowerSeries.X ^ j := by
                rw [mul_pow, mul_pow, ← pow_mul]
                have hex : s ^ 2 + s * j = (s + j) * s := by ring
                calc q ^ (s ^ 2) * (p ^ j * q ^ (s * j) * PowerSeries.X ^ j)
                    = q ^ (s ^ 2) * q ^ (s * j) * p ^ j * PowerSeries.X ^ j := by ring
                  _ = q ^ ((s + j) * s) * p ^ j * PowerSeries.X ^ j := by rw [← pow_add, hex]
              rw [halg, PowerSeries.coeff_mul_X_pow', if_pos hjl]
    rw [hexp, sum_div_rat]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_div, mul_comm (Nat.factorial j : ℚ)]
  rw [hrhs, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨s₁, j₁⟩ _ ⟨s₂, j₂⟩ _ heq
    have h1 : s₁ + j₁ = s₂ + j₂ := congrArg Sigma.fst heq
    have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj heq).2
    subst h2
    exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨k - j, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · rintro ⟨s, j⟩ _
    simp only [Nat.add_sub_cancel]
    have hsub : m - s - j = m - (s + j) := by omega
    rw [hsub]

/-! #### Connected-Species Positivity and Super-Factorial Growth of OEIS A386645 -/

private abbrev HannaCfg (n : ℕ) :=
  Finset (Fin n) × (Fin n → Fin n) × (Fin n → Bool) × (Fin n → Fin n)

private def isValidCfg {n : ℕ} (cfg : HannaCfg n) : Prop :=
  cfg.1.Nonempty ∧
    (∀ x : Fin n, (x ∈ cfg.1 → cfg.2.1 x = x) ∧ (x ∉ cfg.1 → cfg.2.1 x ∈ cfg.1)) ∧
    (∀ x : Fin n, (x ∉ cfg.1 → cfg.2.2.1 x = false) ∧
      (cfg.2.2.1 x = true → ∃ y : Fin n, y ∉ cfg.1 ∧ cfg.2.1 y = x)) ∧
    (∀ x : Fin n, (x ∉ cfg.1 ∧ cfg.2.2.1 (cfg.2.1 x) = false → cfg.2.2.2 x ∈ cfg.1) ∧
      (¬(x ∉ cfg.1 ∧ cfg.2.2.1 (cfg.2.1 x) = false) → cfg.2.2.2 x = x))

private noncomputable def validCfgs (n : ℕ) : Finset (HannaCfg n) :=
  @Finset.filter (HannaCfg n) isValidCfg (Classical.decPred _) Finset.univ

private def cfgAdj {n : ℕ} (cfg : HannaCfg n) (x y : Fin n) : Prop :=
  (x ∉ cfg.1 ∧ cfg.2.1 x = y) ∨ (y ∉ cfg.1 ∧ cfg.2.1 y = x) ∨
    (x ∉ cfg.1 ∧ cfg.2.2.1 (cfg.2.1 x) = false ∧ cfg.2.2.2 x = y) ∨
    (y ∉ cfg.1 ∧ cfg.2.2.1 (cfg.2.1 y) = false ∧ cfg.2.2.2 y = x)

private def isConnCfg {n : ℕ} (cfg : HannaCfg (n + 1)) : Prop :=
  ∀ x : Fin (n + 1), Relation.ReflTransGen (cfgAdj cfg) 0 x

private def cfgWeight {n : ℕ} (aN lN : ℕ → ℕ) (cfg : HannaCfg n) : ℕ :=
  ∏ s ∈ cfg.1,
    if cfg.2.2.1 s = true then
      lN (Finset.univ.filter fun y : Fin n => y ∉ cfg.1 ∧ cfg.2.1 y = s).card
    else
      ∏ t ∈ cfg.1,
        aN (Finset.univ.filter fun y : Fin n =>
          y ∉ cfg.1 ∧ cfg.2.1 y = s ∧ cfg.2.2.2 y = t).card

private noncomputable def combPair : ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (fun j => if j = 0 then 1 else 0, fun _ => 0)
  | n + 1 =>
    let p := combPair n
    let av := ∑ cfg ∈ validCfgs (n + 1), cfgWeight p.1 p.2 cfg
    let lv := ∑ cfg ∈ @Finset.filter _ isConnCfg (Classical.decPred _) (validCfgs (n + 1)),
      cfgWeight p.1 p.2 cfg
    (fun j => if j = n + 1 then av else p.1 j, fun j => if j = n + 1 then lv else p.2 j)

private noncomputable def aComb (n : ℕ) : ℕ := (combPair n).1 n
private noncomputable def lComb (n : ℕ) : ℕ := (combPair n).2 n

private theorem combPair_stable :
    ∀ {m n j : ℕ}, j ≤ m → m ≤ n →
      (combPair n).1 j = (combPair m).1 j ∧ (combPair n).2 j = (combPair m).2 j := by
  intro m n
  induction n with
  | zero =>
    intro j _ hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro j hj hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hne : j ≠ n + 1 := by omega
      simp only [combPair, hne, ↓reduceIte]
      exact ih hj hle

private theorem cfgWeight_congr {n : ℕ} {a₁ a₂ l₁ l₂ : ℕ → ℕ} {cfg : HannaCfg n}
    (hc : cfg.1.Nonempty) (ha : ∀ j < n, a₁ j = a₂ j) (hl : ∀ j < n, l₁ j = l₂ j) :
    cfgWeight a₁ l₁ cfg = cfgWeight a₂ l₂ cfg := by
  obtain ⟨s₀, hs₀⟩ := hc
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs
  · have hss : (Finset.univ.filter fun y : Fin n => y ∉ cfg.1 ∧ cfg.2.1 y = s) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
        have hmem : s₀ ∈ Finset.univ := Finset.mem_univ s₀
        rw [← heq, Finset.mem_filter] at hmem; exact hmem.2.1 hs₀⟩
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    exact hl _ hlt
  · refine Finset.prod_congr rfl fun t _ => ?_
    have hss : (Finset.univ.filter fun y : Fin n =>
        y ∉ cfg.1 ∧ cfg.2.1 y = s ∧ cfg.2.2.2 y = t) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
        have hmem : s₀ ∈ Finset.univ := Finset.mem_univ s₀
        rw [← heq, Finset.mem_filter] at hmem; exact hmem.2.1 hs₀⟩
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    exact ha _ hlt

private theorem aComb_succ (n : ℕ) :
    aComb (n + 1) = ∑ cfg ∈ validCfgs (n + 1), cfgWeight aComb lComb cfg := by
  change (combPair (n + 1)).1 (n + 1) = _
  simp only [combPair, ↓reduceIte]
  refine Finset.sum_congr rfl fun cfg hcfg => ?_
  have hne : cfg.1.Nonempty :=
    ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hcfg).2.1
  refine cfgWeight_congr hne (fun j hj => ?_) (fun j hj => ?_)
  · exact (combPair_stable le_rfl (Nat.lt_succ_iff.mp hj)).1
  · exact (combPair_stable le_rfl (Nat.lt_succ_iff.mp hj)).2

private theorem lComb_succ (n : ℕ) :
    lComb (n + 1) = ∑ cfg ∈ @Finset.filter _ isConnCfg (Classical.decPred _) (validCfgs (n + 1)),
      cfgWeight aComb lComb cfg := by
  change (combPair (n + 1)).2 (n + 1) = _
  simp only [combPair, ↓reduceIte]
  refine Finset.sum_congr rfl fun cfg hcfg => ?_
  have hmem := (@Finset.mem_filter _ isConnCfg (Classical.decPred _) _ _).mp hcfg
  have hne : cfg.1.Nonempty :=
    ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hmem.1).2.1
  refine cfgWeight_congr hne (fun j hj => ?_) (fun j hj => ?_)
  · exact (combPair_stable le_rfl (Nat.lt_succ_iff.mp hj)).1
  · exact (combPair_stable le_rfl (Nat.lt_succ_iff.mp hj)).2

private theorem sum_ordered_partitions {α : Type*} [DecidableEq α] (f : ℕ → ℤ) :
    ∀ (k : ℕ) (A : Finset α),
      ∑ g ∈ Finset.univ.pi (fun _ : A => Finset.range k),
        ∏ i ∈ Finset.range k, f (A.attach.filter fun x => g x (Finset.mem_univ x) = i).card =
      hurwitzPow f k A.card := by
  intro k
  induction k with
  | zero =>
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have hpi : (Finset.univ.pi fun _ : ({} : Finset α) => Finset.range 0) =
          {fun x _ => (Finset.notMem_empty x.1 x.2).elim} := by
        ext g; simp only [Finset.mem_pi, Finset.mem_singleton]
        exact ⟨fun _ => funext fun x => (Finset.notMem_empty x.1 x.2).elim,
          fun _ x => (Finset.notMem_empty x.1 x.2).elim⟩
      simp [hurwitzPow, hurwitzOne]
    · have hemp : Finset.univ.pi (fun _ : A => Finset.range 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro g hg
        exact Finset.notMem_empty _ (Finset.mem_pi.mp hg ⟨a, ha⟩ (Finset.mem_univ _))
      have hpos : ∃ m, A.card = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨a, ha⟩).ne'
      rcases hpos with ⟨m, hm⟩
      simp [hm, hurwitzPow, hurwitzOne]
  | succ k ih =>
    intro A
    have hsplit :
        ∑ g ∈ Finset.univ.pi (fun _ : A => Finset.range (k + 1)),
          ∏ i ∈ Finset.range (k + 1),
            f (A.attach.filter fun x => g x (Finset.mem_univ x) = i).card =
        ∑ B ∈ A.powerset,
          (∑ h ∈ Finset.univ.pi (fun _ : B => Finset.range k),
            ∏ i ∈ Finset.range k,
              f (B.attach.filter fun x => h x (Finset.mem_univ x) = i).card) *
            f (A.card - B.card) := by
      rw [Finset.sum_congr rfl fun B _ => Finset.sum_mul _ _ _, Finset.sum_sigma']
      refine Finset.sum_bij
        (fun g _ => ⟨A.filter (fun a => ∃ ha : a ∈ A, g ⟨a, ha⟩ (Finset.mem_univ _) < k),
          fun b _ => g ⟨b.1, (Finset.mem_filter.mp b.2).1⟩ (Finset.mem_univ _)⟩)
        ?_ ?_ ?_ ?_
      · intro g _
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.filter_subset, true_and,
          Finset.mem_pi, Finset.mem_range]
        rintro ⟨b, hb⟩ _
        obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp hb).2
        exact hlt
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Sigma.mk.injEq] at heq
        obtain ⟨hB, hfn⟩ := heq
        funext ⟨a, ha⟩ hmem
        have hm₁ : g₁ ⟨a, ha⟩ hmem < k + 1 :=
          Finset.mem_range.mp (Finset.mem_pi.mp hg₁ ⟨a, ha⟩ hmem)
        have hm₂ : g₂ ⟨a, ha⟩ hmem < k + 1 :=
          Finset.mem_range.mp (Finset.mem_pi.mp hg₂ ⟨a, ha⟩ hmem)
        by_cases hlt : g₁ ⟨a, ha⟩ hmem < k
        · have ha₁ : a ∈ A.filter (fun x => ∃ hx : x ∈ A, g₁ ⟨x, hx⟩ (Finset.mem_univ _) < k) :=
            Finset.mem_filter.mpr ⟨ha, ha, hlt⟩
          have ha₂ : a ∈ A.filter (fun x => ∃ hx : x ∈ A, g₂ ⟨x, hx⟩ (Finset.mem_univ _) < k) :=
            hB ▸ ha₁
          have hdep : ∀ (B₁ B₂ : Finset α)
              (f₁ : ∀ x : B₁, x ∈ Finset.univ → ℕ) (f₂ : ∀ x : B₂, x ∈ Finset.univ → ℕ),
              B₁ = B₂ → HEq f₁ f₂ → ∀ (x : α) (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂),
                f₁ ⟨x, hx₁⟩ (Finset.mem_univ _) = f₂ ⟨x, hx₂⟩ (Finset.mem_univ _) := by
            rintro B₁ _ f₁ f₂ rfl hf x hx₁ _; cases eq_of_heq hf; rfl
          exact hdep _ _ _ _ hB hfn a ha₁ ha₂
        · have hnot₁ : a ∉ A.filter
              (fun x => ∃ hx : x ∈ A, g₁ ⟨x, hx⟩ (Finset.mem_univ _) < k) := by
            simp [ha, hlt]
          have hnot₂ : a ∉ A.filter (fun x => ∃ hx : x ∈ A, g₂ ⟨x, hx⟩ (Finset.mem_univ _) < k) :=
            hB ▸ hnot₁
          have hge₂ : ¬ g₂ ⟨a, ha⟩ hmem < k := fun h => hnot₂ (Finset.mem_filter.mpr ⟨ha, ha, h⟩)
          omega
      · rintro ⟨B, h⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi,
          Finset.mem_range] at hp
        refine ⟨fun x _ => if hx : x.1 ∈ B then h ⟨x.1, hx⟩ (Finset.mem_univ _) else k, ?_, ?_⟩
        · simp only [Finset.mem_pi, Finset.mem_range]
          intro x _
          split_ifs with hx
          · exact Nat.lt_succ_of_lt (hp.2 ⟨x.1, hx⟩ (Finset.mem_univ _))
          · omega
        · have hBeq : A.filter (fun a => ∃ ha : a ∈ A,
              (if hx : a ∈ B then h ⟨a, hx⟩ (Finset.mem_univ _) else k) < k) = B := by
            ext a
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hlt⟩
              by_cases hab : a ∈ B
              · exact hab
              · simp [hab] at hlt
            · intro hab
              exact ⟨hp.1 hab, hp.1 hab, by simp [hab, hp.2 ⟨a, hab⟩ (Finset.mem_univ _)]⟩
          have hsig : ∀ (B₁ B₂ : Finset α)
              (f₁ : ∀ x : B₁, x ∈ Finset.univ → ℕ) (f₂ : ∀ x : B₂, x ∈ Finset.univ → ℕ),
              B₁ = B₂ → (∀ (x : α) (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂),
                f₁ ⟨x, hx₁⟩ (Finset.mem_univ _) = f₂ ⟨x, hx₂⟩ (Finset.mem_univ _)) →
              (⟨B₁, f₁⟩ : (C : Finset α) × (∀ x : C, x ∈ Finset.univ → ℕ)) = ⟨B₂, f₂⟩ := by
            rintro B₁ _ f₁ f₂ rfl hfg
            exact Sigma.ext rfl (heq_of_eq (funext fun ⟨x, hx⟩ => funext fun _ => hfg x hx hx))
          exact hsig _ _ _ _ hBeq fun b _ hb => dif_pos hb
      · intro g hg
        rw [Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hilt : i < k := Finset.mem_range.mp hi
          congr 1
          have hlt_of : ∀ x : A, g x (Finset.mem_univ x) = i →
              g x (Finset.mem_univ x) < k := fun _ hgi => by omega
          refine Finset.card_bij (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2,
            hlt_of x (Finset.mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx ⊢
            exact hx
          · intro x₁ _ x₂ _ heq
            exact Subtype.ext (Subtype.mk.inj heq)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hy
            exact ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, by simp [hy], Subtype.ext rfl⟩
        · congr 1
          set B := A.filter (fun a => ∃ ha : a ∈ A, g ⟨a, ha⟩ (Finset.mem_univ _) < k)
          have hcard : (A \ B).card = A.card - B.card :=
            Finset.card_sdiff_of_subset (Finset.filter_subset _ A)
          rw [← hcard]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
            simp [B, x.2, hx]
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro a ha
            simp only [Finset.mem_sdiff, B, Finset.mem_filter] at ha
            have hlt : g ⟨a, ha.1⟩ (Finset.mem_univ _) < k + 1 :=
              Finset.mem_range.mp (Finset.mem_pi.mp hg ⟨a, ha.1⟩ (Finset.mem_univ _))
            have hge : ¬ g ⟨a, ha.1⟩ (Finset.mem_univ _) < k := fun h => ha.2 ⟨ha.1, ha.1, h⟩
            exact ⟨⟨a, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by omega⟩, rfl⟩
    rw [hsplit]
    simp only [ih, hurwitzPow, hurwitzMul]
    have hps : A.powerset = (Finset.range (A.card + 1)).biUnion A.powersetCard := by
      ext B; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun h => ⟨B.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
        fun ⟨_, _, h, _⟩ => h⟩
    rw [hps, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∑ B ∈ A.powersetCard j, hurwitzPow f k B.card * f (A.card - B.card) =
          ∑ _B ∈ A.powersetCard j, hurwitzPow f k j * f (A.card - j) :=
        Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun B h₁ h₂ =>
        hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)

private theorem sum_fiber_weight {n : ℕ} (aN lN : ℕ → ℕ) (S : Finset (Fin n)) (hS : S.Nonempty)
    (W : Fin n → Fin n) (hW : ∀ x, (x ∈ S → W x = x) ∧ (x ∉ S → W x ∈ S)) :
    (∑ cfg ∈ (validCfgs n).filter (fun c => c.1 = S ∧ c.2.1 = W),
      (cfgWeight aN lN cfg : ℤ)) =
    ∏ s ∈ S,
      (hurwitzPow (fun j => (aN j : ℤ)) S.card
          (Finset.univ.filter fun y : Fin n => y ∉ S ∧ W y = s).card +
        if (Finset.univ.filter fun y : Fin n => y ∉ S ∧ W y = s).card = 0 then 0
        else (lN (Finset.univ.filter fun y : Fin n => y ∉ S ∧ W y = s).card : ℤ)) := by
  have heS : ∃ e : S ≃ Fin S.card, True :=
    ⟨Fintype.equivFinOfCardEq (Fintype.card_coe S), trivial⟩
  obtain ⟨eS, _⟩ := heS
  set Ws : Fin n → Finset (Fin n) := fun s => Finset.univ.filter fun y => y ∉ S ∧ W y = s
  set choiceSet : ∀ s : S, Finset (Bool × (∀ y : Ws s, y ∈ Finset.univ → ℕ)) := fun s =>
    (if (Ws s.1).Nonempty then
      ({(true, fun _ _ => 0)} : Finset (Bool × (∀ y : Ws s, y ∈ Finset.univ → ℕ)))
    else ∅) ∪
      (Finset.univ.pi fun _ : Ws s.1 => Finset.range S.card).image (fun u => (false, u))
  set localWt : ∀ s : S, Bool × (∀ y : Ws s, y ∈ Finset.univ → ℕ) → ℤ := fun s ch =>
    if ch.1 = true then (lN (Ws s.1).card : ℤ)
    else ∏ i ∈ Finset.range S.card,
      (aN ((Ws s.1).attach.filter fun y => ch.2 y (Finset.mem_univ y) = i).card : ℤ)
  have hprod :
      (∏ s ∈ S.attach, ∑ ch ∈ choiceSet s, localWt s ch) =
      ∑ fam ∈ Finset.univ.pi (fun s : S => choiceSet s),
        ∏ s ∈ S.attach, localWt s (fam s (Finset.mem_univ s)) := by
    have huniv : S.attach = (Finset.univ : Finset S) := rfl
    rw [huniv, Finset.prod_sum]
    exact Finset.sum_congr rfl fun fam _ =>
      Finset.prod_attach (Finset.univ : Finset S) (fun s => localWt s (fam s (Finset.mem_univ s)))
  have hlocal : ∀ s : S, ∑ ch ∈ choiceSet s, localWt s ch =
      hurwitzPow (fun j => (aN j : ℤ)) S.card (Ws s.1).card +
        if (Ws s.1).card = 0 then 0 else (lN (Ws s.1).card : ℤ) := by
    intro s
    have hdisj : Disjoint
        (if (Ws s.1).Nonempty then
          ({(true, fun _ _ => 0)} : Finset (Bool × (∀ y : Ws s, y ∈ Finset.univ → ℕ)))
        else ∅)
        ((Finset.univ.pi fun _ : Ws s.1 => Finset.range S.card).image (fun u => (false, u))) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₂ with ⟨u, _, rfl⟩
      by_cases hne : (Ws s.1).Nonempty
      · rw [if_pos hne, Finset.mem_singleton] at hx₁
        exact Bool.false_ne_true (congrArg Prod.fst hx₁)
      · rw [if_neg hne] at hx₁; exact Finset.notMem_empty _ hx₁
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    have h0 : ∑ u ∈ Finset.univ.pi (fun _ : Ws s.1 => Finset.range S.card),
        localWt s (false, u) = hurwitzPow (fun j => (aN j : ℤ)) S.card (Ws s.1).card := by
      simp only [localWt, Bool.false_eq_true, ↓reduceIte]
      exact sum_ordered_partitions (fun j => (aN j : ℤ)) S.card (Ws s.1)
    have h1 : (∑ ch ∈ (if (Ws s.1).Nonempty then
        ({(true, fun _ _ => 0)} : Finset (Bool × (∀ y : Ws s, y ∈ Finset.univ → ℕ))) else ∅),
        localWt s ch) = if (Ws s.1).card = 0 then 0 else (lN (Ws s.1).card : ℤ) := by
      by_cases hne : (Ws s.1).Nonempty
      · have hne0 : (Ws s.1).card ≠ 0 := (Finset.card_pos.mpr hne).ne'
        rw [if_pos hne, if_neg hne0, Finset.sum_singleton]; rfl
      · have hne0 : (Ws s.1).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        rw [if_neg hne, if_pos hne0, Finset.sum_empty]
    rw [h0, h1, add_comm]
  have hrhs : (∏ s ∈ S, (hurwitzPow (fun j => (aN j : ℤ)) S.card (Ws s).card +
      if (Ws s).card = 0 then 0 else (lN (Ws s).card : ℤ))) =
      ∏ s ∈ S.attach, ∑ ch ∈ choiceSet s, localWt s ch := by
    rw [← Finset.prod_attach S]
    exact Finset.prod_congr rfl fun s _ => (hlocal s).symm
  rw [hrhs, hprod]
  symm
  refine Finset.sum_bij
    (fun fam _ =>
      let tag : Fin n → Bool := fun x =>
        if hx : x ∈ S then (fam ⟨x, hx⟩ (Finset.mem_univ _)).1 else false
      let U : Fin n → Fin n := fun x =>
        if hx : x ∉ S ∧ tag (W x) = false then
          have hWx : W x ∈ S := (hW x).2 hx.1
          have hy : x ∈ Ws (W x) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.1, rfl⟩
          let idx := (fam ⟨W x, hWx⟩ (Finset.mem_univ _)).2 ⟨x, hy⟩ (Finset.mem_univ _)
          if hlt : idx < S.card then (eS.symm ⟨idx, hlt⟩).1 else W x
        else x
      (S, W, tag, U))
    ?_ ?_ ?_ ?_
  · intro fam hfam
    rw [Finset.mem_filter]
    refine ⟨(@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hS, hW, ?_, ?_⟩, rfl, rfl⟩
    · intro x
      refine ⟨fun hx => by simp [hx], fun htx => ?_⟩
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceDIte] at htx
        have hch := Finset.mem_pi.mp hfam ⟨x, hx⟩ (Finset.mem_univ _)
        simp only [choiceSet, Finset.mem_union, Finset.mem_image] at hch
        rcases hch with hch | ⟨u, _, hu⟩
        · by_cases hne : (Ws x).Nonempty
          · obtain ⟨y, hy⟩ := hne
            exact ⟨y, (Finset.mem_filter.mp hy).2⟩
          · rw [if_neg hne] at hch; exact absurd hch (Finset.notMem_empty _)
        · have : false = true := (congrArg Prod.fst hu).trans htx
          exact absurd this Bool.false_ne_true
      · simp [hx] at htx
    · intro x
      refine ⟨fun hx => ?_, fun hx => dif_neg hx⟩
      dsimp only
      rw [dif_pos hx]
      split_ifs with hlt
      · exact (eS.symm ⟨_, hlt⟩).2
      · exact (hW x).2 hx.1
  · intro fam₁ hf₁ fam₂ hf₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, _, htag, hU⟩ := heq
    funext ⟨s, hs⟩ _
    have ht : (fam₁ ⟨s, hs⟩ (Finset.mem_univ _)).1 = (fam₂ ⟨s, hs⟩ (Finset.mem_univ _)).1 := by
      have := congrFun htag s
      simpa [hs] using this
    have hc₁ := Finset.mem_pi.mp hf₁ ⟨s, hs⟩ (Finset.mem_univ _)
    have hc₂ := Finset.mem_pi.mp hf₂ ⟨s, hs⟩ (Finset.mem_univ _)
    cases hts : (fam₁ ⟨s, hs⟩ (Finset.mem_univ _)).1
    · have hts₂ : (fam₂ ⟨s, hs⟩ (Finset.mem_univ _)).1 = false := ht.symm.trans hts
      refine Prod.ext (hts.trans hts₂.symm) ?_
      funext ⟨y, hy⟩ _
      have hy' := (Finset.mem_filter.mp hy).2
      have hcond₁ : y ∉ S ∧ (if hx : W y ∈ S then (fam₁ ⟨W y, hx⟩ (Finset.mem_univ _)).1
          else false) = false := ⟨hy'.1, by cases hy'.2; simp [hs, hts]⟩
      have hcond₂ : y ∉ S ∧ (if hx : W y ∈ S then (fam₂ ⟨W y, hx⟩ (Finset.mem_univ _)).1
          else false) = false := ⟨hy'.1, by cases hy'.2; simp [hs, hts₂]⟩
      have hl₁ : (fam₁ ⟨s, hs⟩ (Finset.mem_univ _)).2 ⟨y, hy⟩ (Finset.mem_univ _) < S.card := by
        simp only [choiceSet, Finset.mem_union, Finset.mem_image] at hc₁
        rcases hc₁ with hc₁ | ⟨u, hu, heu⟩
        · by_cases hne : (Ws s).Nonempty
          · rw [if_pos hne, Finset.mem_singleton] at hc₁
            exact absurd ((congrArg Prod.fst hc₁).symm.trans hts) Bool.false_ne_true.symm
          · rw [if_neg hne] at hc₁; exact absurd hc₁ (Finset.notMem_empty _)
        · have hu' := (Prod.mk.inj heu).2
          rw [← hu']
          exact Finset.mem_range.mp (Finset.mem_pi.mp hu ⟨y, hy⟩ (Finset.mem_univ _))
      have hl₂ : (fam₂ ⟨s, hs⟩ (Finset.mem_univ _)).2 ⟨y, hy⟩ (Finset.mem_univ _) < S.card := by
        simp only [choiceSet, Finset.mem_union, Finset.mem_image] at hc₂
        rcases hc₂ with hc₂ | ⟨u, hu, heu⟩
        · by_cases hne : (Ws s).Nonempty
          · rw [if_pos hne, Finset.mem_singleton] at hc₂
            exact absurd ((congrArg Prod.fst hc₂).symm.trans hts₂) Bool.false_ne_true.symm
          · rw [if_neg hne] at hc₂; exact absurd hc₂ (Finset.notMem_empty _)
        · have hu' := (Prod.mk.inj heu).2
          rw [← hu']
          exact Finset.mem_range.mp (Finset.mem_pi.mp hu ⟨y, hy⟩ (Finset.mem_univ _))
      have hUy := congrFun hU y
      simp only [hcond₁, hcond₂] at hUy
      have hWyeq : W y = s := hy'.2
      subst hWyeq
      simp only [hl₁, hl₂, ↓reduceDIte] at hUy
      have hinj := eS.symm.injective (Subtype.ext hUy)
      exact congrArg Fin.val hinj
    · have hts₂ : (fam₂ ⟨s, hs⟩ (Finset.mem_univ _)).1 = true := ht.symm.trans hts
      have he₁ : fam₁ ⟨s, hs⟩ (Finset.mem_univ _) = (true, fun _ _ => 0) := by
        simp only [choiceSet, Finset.mem_union, Finset.mem_image] at hc₁
        rcases hc₁ with hc₁ | ⟨u, _, heu⟩
        · split_ifs at hc₁
          · exact Finset.mem_singleton.mp hc₁
          · exact absurd hc₁ (Finset.notMem_empty _)
        · exact absurd ((congrArg Prod.fst heu).trans hts) Bool.false_ne_true
      have he₂ : fam₂ ⟨s, hs⟩ (Finset.mem_univ _) = (true, fun _ _ => 0) := by
        simp only [choiceSet, Finset.mem_union, Finset.mem_image] at hc₂
        rcases hc₂ with hc₂ | ⟨u, _, heu⟩
        · split_ifs at hc₂
          · exact Finset.mem_singleton.mp hc₂
          · exact absurd hc₂ (Finset.notMem_empty _)
        · exact absurd ((congrArg Prod.fst heu).trans hts₂) Bool.false_ne_true
      rw [he₁, he₂]
  · intro cfg hcfg
    rcases cfg with ⟨S0, W0, tag, U⟩
    rw [Finset.mem_filter] at hcfg
    obtain ⟨hv, hS0, hW0⟩ := hcfg
    replace hS0 : S0 = S := hS0
    replace hW0 : W0 = W := hW0
    subst S0; subst W0
    have hv' := ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hv).2
    refine ⟨fun s _ =>
      if tag s.1 = true then (true, fun _ _ => 0)
      else (false, fun y _ =>
        if hU : U y.1 ∈ S then (eS ⟨U y.1, hU⟩).1 else 0), ?_, ?_⟩
    · simp only [Finset.mem_pi]
      intro s _
      by_cases hts : tag s.1 = true
      · obtain ⟨y, hy⟩ := (hv'.2.2.1 s.1).2 hts
        have hne : (Ws s.1).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
        simp only [hts, ↓reduceIte, choiceSet, if_pos hne, Finset.mem_union,
          Finset.mem_singleton, true_or]
      · simp only [hts, Bool.false_eq_true, ↓reduceIte, choiceSet, Finset.mem_union,
          Finset.mem_image]
        right
        refine ⟨_, Finset.mem_pi.mpr fun y _ => Finset.mem_range.mpr ?_, rfl⟩
        have hy' := (Finset.mem_filter.mp y.2).2
        have htf : tag (W y.1) = false := by rw [hy'.2]; exact Bool.eq_false_iff.mpr hts
        have hUy : U y.1 ∈ S := (hv'.2.2.2 y.1).1 ⟨hy'.1, htf⟩
        simp [hUy]
    · simp only [Prod.mk.injEq, true_and]
      have hteq : (fun x => if hx : x ∈ S then
          (if tag x = true then (true, fun (y : Ws x) (_ : y ∈ Finset.univ) => 0)
           else (false, fun (y : Ws x) (_ : y ∈ Finset.univ) =>
             if hU : U y.1 ∈ S then (eS ⟨U y.1, hU⟩).1 else 0)).1
          else false) = tag := by
        funext x
        by_cases hx : x ∈ S
        · rw [dif_pos hx]; cases htx : tag x <;> simp
        · rw [dif_neg hx]; exact ((hv'.2.2.1 x).1 hx).symm
      refine ⟨hteq, ?_⟩
      funext x
      have hcond_eq : (x ∉ S ∧ (if h : W x ∈ S then
          (if tag (W x) = true then (true, fun (y : Ws (W x)) (_ : y ∈ Finset.univ) => 0)
           else (false, fun (y : Ws (W x)) (_ : y ∈ Finset.univ) =>
             if hU : U y.1 ∈ S then (eS ⟨U y.1, hU⟩).1 else 0)).1
          else false) = false) ↔ (x ∉ S ∧ tag (W x) = false) := by
        rw [congrFun hteq (W x)]
      by_cases hcond : x ∉ S ∧ tag (W x) = false
      · have hcond' := hcond_eq.mpr hcond
        have hUx : U x ∈ S := (hv'.2.2.2 x).1 hcond
        have hlt : (eS ⟨U x, hUx⟩).1 < S.card := (eS ⟨U x, hUx⟩).2
        rw [dif_pos hcond']
        simp [hcond.2, hUx, hlt]
      · have hcond' : ¬ _ := fun h => hcond (hcond_eq.mp h)
        rw [dif_neg hcond']
        exact ((hv'.2.2.2 x).2 hcond).symm
  · intro fam hfam
    simp only [cfgWeight, Nat.cast_prod]
    rw [← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hs : s.1 ∈ S := s.2
    have hch := Finset.mem_pi.mp hfam s (Finset.mem_univ s)
    cases hts : (fam s (Finset.mem_univ s)).1
    · simp only [localWt, hs, ↓reduceDIte, hts, Bool.false_eq_true, ↓reduceIte, Nat.cast_prod]
      rw [← Finset.prod_attach S]
      refine Finset.prod_bij (fun i hi => eS.symm ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro i₁ hi₁ i₂ hi₂ heq
        exact congrArg Fin.val (eS.symm.injective heq)
      · intro t _
        exact ⟨(eS t).1, Finset.mem_range.mpr (eS t).2, by simp⟩
      · intro i hi
        have hilt : i < S.card := Finset.mem_range.mp hi
        congr 2
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          have hyi : (fam s (Finset.mem_univ s)).2 y (Finset.mem_univ y) = i :=
            (Finset.mem_filter.mp hy).2
          have hyw := (Finset.mem_filter.mp y.2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw.1, hyw.2, ?_⟩
          have hst : (⟨W y.1, (hW y.1).2 hyw.1⟩ : S) = s := Subtype.ext hyw.2
          have hcond : y.1 ∉ S ∧ (if hx : W y.1 ∈ S then (fam ⟨W y.1, hx⟩ (Finset.mem_univ _)).1
              else false) = false := by
            refine ⟨hyw.1, ?_⟩
            rw [dif_pos ((hW y.1).2 hyw.1)]
            have hf1 : ∀ s₁ s₂ : S, s₁ = s₂ →
                (fam s₁ (Finset.mem_univ s₁)).1 = (fam s₂ (Finset.mem_univ s₂)).1 := by
              rintro _ _ rfl; rfl
            exact (hf1 _ _ hst).trans hts
          rw [dif_pos hcond]
          have heqidx : (fam ⟨W y.1, (hW y.1).2 hyw.1⟩ (Finset.mem_univ _)).2
              ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw.1, rfl⟩⟩
              (Finset.mem_univ _) = i := by
            have hgen : ∀ (s₁ s₂ : S) (hs_eq : s₁.1 = s₂.1) (y₁ : Ws s₁.1) (y₂ : Ws s₂.1),
                y₁.1 = y₂.1 →
                (fam s₁ (Finset.mem_univ s₁)).2 y₁ (Finset.mem_univ y₁) =
                  (fam s₂ (Finset.mem_univ s₂)).2 y₂ (Finset.mem_univ y₂) := by
              rintro ⟨a, ha⟩ ⟨_, hb⟩ rfl ⟨u, hu⟩ ⟨_, hv⟩ rfl; rfl
            exact (hgen ⟨W y.1, (hW y.1).2 hyw.1⟩ s hyw.2
              ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw.1, rfl⟩⟩ y rfl).trans hyi
          simp [heqidx, hilt]
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro z hz
          obtain ⟨_, hzS, hzW, hzU⟩ := Finset.mem_filter.mp hz
          have hzs : z ∈ Ws s.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzS, hzW⟩
          refine ⟨⟨z, hzs⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          have hlz : (fam s (Finset.mem_univ s)).2 ⟨z, hzs⟩ (Finset.mem_univ _) < S.card := by
            simp only [choiceSet, Finset.mem_union, Finset.mem_image] at hch
            rcases hch with hch | ⟨u, hu, heu⟩
            · by_cases hne : (Ws s.1).Nonempty
              · rw [if_pos hne, Finset.mem_singleton] at hch
                exact absurd ((congrArg Prod.fst hch).symm.trans hts) Bool.false_ne_true.symm
              · rw [if_neg hne] at hch; exact absurd hch (Finset.notMem_empty _)
            · rw [← (Prod.mk.inj heu).2]
              exact Finset.mem_range.mp (Finset.mem_pi.mp hu ⟨z, hzs⟩ (Finset.mem_univ _))
          have hWzm : W z ∈ S := (hW z).2 hzS
          have hst : (⟨W z, hWzm⟩ : S) = s := Subtype.ext hzW
          have hcond : z ∉ S ∧ (if hx : W z ∈ S then (fam ⟨W z, hx⟩ (Finset.mem_univ _)).1
              else false) = false := ⟨hzS, by
            rw [dif_pos hWzm]
            have hf1 : ∀ s₁ s₂ : S, s₁ = s₂ →
                (fam s₁ (Finset.mem_univ s₁)).1 = (fam s₂ (Finset.mem_univ s₂)).1 := by
              rintro _ _ rfl; rfl
            exact (hf1 _ _ hst).trans hts⟩
          rw [dif_pos hcond] at hzU
          have hidx_eq : (fam ⟨W z, hWzm⟩ (Finset.mem_univ _)).2
              ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzS, rfl⟩⟩ (Finset.mem_univ _) =
              (fam s (Finset.mem_univ s)).2 ⟨z, hzs⟩ (Finset.mem_univ _) := by
            have hgen : ∀ (s₁ s₂ : S) (_ : s₁.1 = s₂.1) (y₁ : Ws s₁.1) (y₂ : Ws s₂.1),
                y₁.1 = y₂.1 →
                (fam s₁ (Finset.mem_univ s₁)).2 y₁ (Finset.mem_univ y₁) =
                  (fam s₂ (Finset.mem_univ s₂)).2 y₂ (Finset.mem_univ y₂) := by
              rintro ⟨a, ha⟩ ⟨_, hb⟩ rfl ⟨u, hu⟩ ⟨_, hv⟩ rfl; rfl
            exact hgen _ s hzW _ ⟨z, hzs⟩ rfl
          have hsub : (if hlt : (fam s (Finset.mem_univ s)).2 ⟨z, hzs⟩
              (Finset.mem_univ _) < S.card
              then (eS.symm ⟨_, hlt⟩).1 else s.1) = (eS.symm ⟨i, hilt⟩).1 := by
            simpa [hidx_eq, hzW] using hzU
          simp only [hlz, ↓reduceDIte] at hsub
          exact congrArg Fin.val (eS.symm.injective (Subtype.ext hsub))
    · simp [localWt, hs, hts, Ws]

private theorem aComb_rec (n : ℕ) :
    (aComb (n + 1) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.choose (n + 1) k : ℤ) *
          hurwitzPow (hurwitzAdd (hurwitzPow (fun j => (aComb j : ℤ)) k)
            (fun j => if j = 0 then 0 else (lComb j : ℤ))) k (n + 1 - k) := by
  rw [aComb_succ, Nat.cast_sum]
  have hpartS :
      ∑ cfg ∈ validCfgs (n + 1), (cfgWeight aComb lComb cfg : ℤ) =
      ∑ S ∈ Finset.univ.powerset.filter Finset.Nonempty,
        ∑ cfg ∈ (validCfgs (n + 1)).filter (fun c => c.1 = S),
          (cfgWeight aComb lComb cfg : ℤ) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext cfg
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      refine ⟨fun h => ⟨cfg.1,
        ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp h).2.1,
        h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun cfg h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hforS : ∀ S : Finset (Fin (n + 1)), S.Nonempty →
      ∑ cfg ∈ (validCfgs (n + 1)).filter (fun c => c.1 = S), (cfgWeight aComb lComb cfg : ℤ) =
        hurwitzPow (hurwitzAdd (hurwitzPow (fun j => (aComb j : ℤ)) S.card)
          (fun j => if j = 0 then 0 else (lComb j : ℤ))) S.card (n + 1 - S.card) := by
    intro S hS
    set R := Finset.univ \ S
    obtain ⟨eS, _⟩ : ∃ e : S ≃ Fin S.card, True :=
      ⟨Fintype.equivFinOfCardEq (Fintype.card_coe S), trivial⟩
    set wSet := (Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
      (fun W => ∀ x, (x ∈ S → W x = x) ∧ (x ∉ S → W x ∈ S))
    have hpartW :
        ∑ cfg ∈ (validCfgs (n + 1)).filter (fun c => c.1 = S), (cfgWeight aComb lComb cfg : ℤ) =
        ∑ W ∈ wSet, ∑ cfg ∈ (validCfgs (n + 1)).filter (fun c => c.1 = S ∧ c.2.1 = W),
          (cfgWeight aComb lComb cfg : ℤ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext cfg
        simp only [Finset.mem_biUnion, Finset.mem_filter, wSet, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hv, h1⟩ => ⟨cfg.2.1, h1 ▸
          ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hv).2.2.1, hv, h1, rfl⟩,
          fun ⟨_, _, hv, h1, _⟩ => ⟨hv, h1⟩⟩
      · intro W₁ _ W₂ _ hne
        exact Finset.disjoint_left.mpr fun cfg h₁ h₂ =>
        hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
    rw [hpartW]
    have hsumW : ∀ W ∈ wSet,
        ∑ cfg ∈ (validCfgs (n + 1)).filter (fun c => c.1 = S ∧ c.2.1 = W),
          (cfgWeight aComb lComb cfg : ℤ) =
        ∏ s ∈ S, hurwitzAdd (hurwitzPow (fun j => (aComb j : ℤ)) S.card)
          (fun j => if j = 0 then 0 else (lComb j : ℤ))
          (Finset.univ.filter fun y : Fin (n + 1) => y ∉ S ∧ W y = s).card := by
      intro W hW
      exact sum_fiber_weight aComb lComb S hS W (Finset.mem_filter.mp hW).2
    rw [Finset.sum_congr rfl hsumW]
    have hcardR : R.card = n + 1 - S.card := by
      simp [R, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    rw [← hcardR, ← sum_ordered_partitions _ S.card R]
    refine Finset.sum_bij
      (fun W hW => fun y _ => (eS ⟨W y.1, (Finset.mem_filter.mp hW).2 y.1 |>.2
        (Finset.mem_sdiff.mp y.2).2⟩).1)
      ?_ ?_ ?_ ?_
    · intro W hW
      exact Finset.mem_pi.mpr fun y _ => Finset.mem_range.mpr (eS _).2
    · intro W₁ hW₁ W₂ hW₂ heq
      funext x
      by_cases hx : x ∈ S
      · rw [((Finset.mem_filter.mp hW₁).2 x).1 hx, ((Finset.mem_filter.mp hW₂).2 x).1 hx]
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have hv := congrFun (congrFun heq ⟨x, hxR⟩) (Finset.mem_univ _)
        exact congrArg Subtype.val (eS.injective (Fin.ext hv))
    · intro g hg
      refine ⟨fun x => if hx : x ∈ R then
        let i := g ⟨x, hx⟩ (Finset.mem_univ _)
        if hlt : i < S.card then (eS.symm ⟨i, hlt⟩).1 else x else x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
        · have hnR : x ∉ R := by simp [R, hx]
          simp [hnR]
        · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          have hlt : g ⟨x, hxR⟩ (Finset.mem_univ _) < S.card :=
            Finset.mem_range.mp (Finset.mem_pi.mp hg ⟨x, hxR⟩ (Finset.mem_univ _))
          simp [hxR, hlt, (eS.symm ⟨_, hlt⟩).2]
      · funext ⟨y, hy⟩ _
        have hlt : g ⟨y, hy⟩ (Finset.mem_univ _) < S.card :=
          Finset.mem_range.mp (Finset.mem_pi.mp hg ⟨y, hy⟩ (Finset.mem_univ _))
        simp [hy, hlt]
    · intro W hW
      rw [← Finset.prod_attach S]
      refine Finset.prod_bij (fun s _ => (eS s).1) ?_ ?_ ?_ ?_
      · intro s _; exact Finset.mem_range.mpr (eS s).2
      · intro s₁ _ s₂ _ h; exact eS.injective (Fin.ext h)
      · intro i hi
        exact ⟨eS.symm ⟨i, Finset.mem_range.mp hi⟩, Finset.mem_attach _ _, by simp⟩
      · intro s _
        congr 1
        refine Finset.card_bij (fun y hy => ⟨y, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩⟩) ?_ ?_ ?_
        · intro y hy
          have hyw := (Finset.mem_filter.mp hy).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
          exact congrArg Fin.val (congrArg eS (Subtype.ext hyw.2))
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro z hz
          have hzi := (Finset.mem_filter.mp hz).2
          have hzS : z.1 ∉ S := (Finset.mem_sdiff.mp z.2).2
          have hWz : W z.1 = s.1 := congrArg Subtype.val (eS.injective (Fin.ext hzi))
          exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hWz⟩, Subtype.ext rfl⟩
  rw [hpartS, Finset.sum_congr rfl fun S hS => hforS S (Finset.mem_filter.mp hS).2]
  have hcards :
      Finset.univ.powerset.filter (Finset.Nonempty (α := Fin (n + 1))) =
        (Finset.Icc 1 (n + 1)).biUnion
          (fun k => (Finset.univ : Finset (Fin (n + 1))).powersetCard k) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    refine ⟨fun h => ⟨S.card, ⟨Finset.card_pos.mpr h, ?_⟩, rfl⟩,
      fun ⟨k, hk, hc⟩ => Finset.card_pos.mp (by omega)⟩
    simpa using Finset.card_le_univ S
  rw [hcards, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, S.card = k :=
      fun S hS => (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_congr rfl fun S hS => by rw [hc S hS], Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun S h₁ h₂ =>
    hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)

private theorem cfgAdj_symm {n : ℕ} (cfg : HannaCfg n) {x y : Fin n}
    (h : cfgAdj cfg x y) : cfgAdj cfg y x := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem reflTransGen_cfgAdj_symm {n : ℕ} (cfg : HannaCfg n) {x y : Fin n}
    (h : Relation.ReflTransGen (cfgAdj cfg) x y) : Relation.ReflTransGen (cfgAdj cfg) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single (cfgAdj_symm cfg hs)).trans ih

private theorem comp_split_card (n : ℕ) (C : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ C)
    (hproper : C.card < n + 1) :
    ∑ cfg ∈ @Finset.filter _ (fun c : HannaCfg (n + 1) =>
        (∀ x : Fin (n + 1), x ∈ C ↔ Relation.ReflTransGen (cfgAdj c) 0 x))
        (Classical.decPred _) (validCfgs (n + 1)),
      cfgWeight aComb lComb cfg =
    lComb C.card * aComb (n + 1 - C.card) := by
  set j := C.card - 1
  have hCj : C.card = j + 1 := by
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  set D := Finset.univ \ C
  have hDcard : D.card = n + 1 - (j + 1) := by
    rw [← hCj]; simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ C)]
  have hDpos : 1 ≤ D.card := by omega
  have heC0 : ∃ e : Fin (j + 1) ≃ C, e 0 = ⟨0, h0⟩ := by
    let e0 : Fin (j + 1) ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCj])).symm
    exact ⟨(Equiv.swap 0 (e0.symm ⟨0, h0⟩)).trans e0, by simp⟩
  obtain ⟨eC, heC0⟩ := heC0
  let eD : Fin (n + 1 - (j + 1)) ≃ D :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hDcard])).symm
  rw [hCj, lComb_succ j]
  obtain ⟨r, hr⟩ : ∃ r, n + 1 - (j + 1) = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [hr, aComb_succ r, Finset.sum_mul_sum, ← Finset.sum_product']
  let eD' : Fin (r + 1) ≃ D := (finCongr hr.symm).trans eD
  let connJ := @Finset.filter _ isConnCfg (Classical.decPred _) (validCfgs (j + 1))
  let glue : HannaCfg (j + 1) × HannaCfg (r + 1) → HannaCfg (n + 1) := fun p =>
    let c1 := p.1; let c2 := p.2
    let S := c1.1.image (fun x => (eC x).1) ∪ c2.1.image (fun y => (eD' y).1)
    let W : Fin (n + 1) → Fin (n + 1) := fun z =>
      if hz : z ∈ C then (eC (c1.2.1 (eC.symm ⟨z, hz⟩))).1
      else (eD' (c2.2.1 (eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩))).1
    let tag : Fin (n + 1) → Bool := fun z =>
      if hz : z ∈ C then c1.2.2.1 (eC.symm ⟨z, hz⟩)
      else c2.2.2.1 (eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩)
    let U : Fin (n + 1) → Fin (n + 1) := fun z =>
      if hz : z ∈ C then (eC (c1.2.2.2 (eC.symm ⟨z, hz⟩))).1
      else (eD' (c2.2.2.2 (eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩))).1
    (S, W, tag, U)
  have hmemS_C : ∀ (c1 : HannaCfg (j + 1)) (c2 : HannaCfg (r + 1)) (x : Fin (j + 1)),
      (eC x).1 ∈ (glue (c1, c2)).1 ↔ x ∈ c1.1 := by
    intro c1 c2 x
    simp only [glue, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨x', hx', heq⟩ | ⟨y', _, heq⟩)
      · exact (eC.injective (Subtype.ext heq)) ▸ hx'
      · have hC : (eC x).1 ∈ C := (eC x).2
        have hnC : (eD' y').1 ∉ C := (Finset.mem_sdiff.mp (eD' y').2).2
        exact absurd (heq ▸ hC) hnC
    · intro hx; exact Or.inl ⟨x, hx, rfl⟩
  have hmemS_D : ∀ (c1 : HannaCfg (j + 1)) (c2 : HannaCfg (r + 1)) (y : Fin (r + 1)),
      (eD' y).1 ∈ (glue (c1, c2)).1 ↔ y ∈ c2.1 := by
    intro c1 c2 y
    simp only [glue, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨x', _, heq⟩ | ⟨y', hy', heq⟩)
      · have hC : (eC x').1 ∈ C := (eC x').2
        have hnC : (eD' y).1 ∉ C := (Finset.mem_sdiff.mp (eD' y).2).2
        exact absurd (heq ▸ hC) hnC
      · exact (eD'.injective (Subtype.ext heq)) ▸ hy'
    · intro hy; exact Or.inr ⟨y, hy, rfl⟩
  have hadj_stay : ∀ (c1 : HannaCfg (j + 1)) (c2 : HannaCfg (r + 1)) {u v : Fin (n + 1)},
      cfgAdj (glue (c1, c2)) u v → (u ∈ C ↔ v ∈ C) := by
    intro c1 c2 u v hadj
    have hstep : ∀ a b, (a ∉ (glue (c1, c2)).1 ∧ (glue (c1, c2)).2.1 a = b) → (a ∈ C ↔ b ∈ C) := by
      intro a b ⟨_, hW⟩; subst hW
      by_cases ha : a ∈ C
      · simp [glue, ha, (eC _).2]
      · have hn :
            (eD' (c2.2.1 (eD'.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩))).1 ∉ C :=
          (Finset.mem_sdiff.mp (eD' _).2).2
        simp [glue, ha, hn]
    have hstepU : ∀ a b, (a ∉ (glue (c1, c2)).1 ∧
        (glue (c1, c2)).2.2.1 ((glue (c1, c2)).2.1 a) = false ∧
        (glue (c1, c2)).2.2.2 a = b) → (a ∈ C ↔ b ∈ C) := by
      intro a b ⟨_, _, hU⟩; subst hU
      by_cases ha : a ∈ C
      · simp [glue, ha, (eC _).2]
      · have hn :
            (eD' (c2.2.2.2 (eD'.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩))).1 ∉ C :=
          (Finset.mem_sdiff.mp (eD' _).2).2
        simp [glue, ha, hn]
    rcases hadj with h | h | h | h
    · exact hstep u v h
    · exact (hstep v u h).symm
    · exact hstepU u v h
    · exact (hstepU v u h).symm
  have hadj_C : ∀ (c1 : HannaCfg (j + 1)) (c2 : HannaCfg (r + 1)) (x y : Fin (j + 1)),
      cfgAdj c1 x y → cfgAdj (glue (c1, c2)) (eC x).1 (eC y).1 := by
    intro c1 c2 x y h
    have hxC : (eC x).1 ∈ C := (eC x).2
    have hyC : (eC y).1 ∈ C := (eC y).2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨(hmemS_C c1 c2 x).not.mpr h1, by simp [glue, hxC, h2]⟩
    · exact Or.inr (Or.inl ⟨(hmemS_C c1 c2 y).not.mpr h1, by simp [glue, hyC, h2]⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨(hmemS_C c1 c2 x).not.mpr h1, ?_, by simp [glue, hxC, h3]⟩))
      simp [glue, hxC, (eC (c1.2.1 x)).2, h2]
    · refine Or.inr (Or.inr (Or.inr ⟨(hmemS_C c1 c2 y).not.mpr h1, ?_, by simp [glue, hyC, h3]⟩))
      simp [glue, hyC, (eC (c1.2.1 y)).2, h2]
  symm
  refine Finset.sum_bij (fun p _ => glue p) ?_ ?_ ?_ ?_
  · rintro ⟨c1, c2⟩ hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hv1, hconn1⟩ := (@Finset.mem_filter _ isConnCfg (Classical.decPred _) _ _).mp hp1
    have hv1' := ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hv1).2
    have hv2' := ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hp2).2
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · obtain ⟨s1, hs1⟩ := hv1'.1
      refine ⟨⟨(eC s1).1, (hmemS_C c1 c2 s1).mpr hs1⟩, fun z => ?_, fun z => ?_, fun z => ?_⟩
      · by_cases hz : z ∈ C
        · set x := eC.symm ⟨z, hz⟩
          have hzx : (eC x).1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, hz⟩)
          refine ⟨fun hS => ?_, fun hS => ?_⟩
          · have hx1 : x ∈ c1.1 := (hmemS_C c1 c2 x).mp (hzx.symm ▸ hS)
            change (if h : z ∈ C then (eC (c1.2.1 (eC.symm ⟨z, h⟩))).1 else _) = z
            rw [dif_pos hz, (hv1'.2.1 x).1 hx1, hzx]
          · have hx1 : x ∉ c1.1 := fun h => hS (hzx ▸ (hmemS_C c1 c2 x).mpr h)
            simp only [glue, hz, ↓reduceDIte]
            exact (hmemS_C c1 c2 _).mpr ((hv1'.2.1 x).2 hx1)
        · have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
          set y := eD'.symm ⟨z, hzD⟩
          have hzy : (eD' y).1 = z := congrArg Subtype.val (eD'.apply_symm_apply ⟨z, hzD⟩)
          refine ⟨fun hS => ?_, fun hS => ?_⟩
          · have hy2 : y ∈ c2.1 := (hmemS_D c1 c2 y).mp (hzy.symm ▸ hS)
            change (if h : z ∈ C then _ else
              (eD' (c2.2.1 (eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩⟩))).1) = z
            rw [dif_neg hz, (hv2'.2.1 y).1 hy2, hzy]
          · have hy2 : y ∉ c2.1 := fun h => hS (hzy ▸ (hmemS_D c1 c2 y).mpr h)
            simp only [glue, hz, ↓reduceDIte]
            exact (hmemS_D c1 c2 _).mpr ((hv2'.2.1 y).2 hy2)
      · by_cases hz : z ∈ C
        · set x := eC.symm ⟨z, hz⟩
          have hzx : (eC x).1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, hz⟩)
          refine ⟨fun hS => ?_, fun ht => ?_⟩
          · have hx1 : x ∉ c1.1 := fun h => hS (hzx ▸ (hmemS_C c1 c2 x).mpr h)
            change (if h : z ∈ C then c1.2.2.1 (eC.symm ⟨z, h⟩) else _) = false
            rw [dif_pos hz]; exact (hv1'.2.2.1 x).1 hx1
          · simp only [glue, hz, ↓reduceDIte] at ht
            obtain ⟨w, hw1, hw2⟩ := (hv1'.2.2.1 x).2 ht
            refine ⟨(eC w).1, (hmemS_C c1 c2 w).not.mpr hw1, ?_⟩
            change (if h : (eC w).1 ∈ C then (eC (c1.2.1 (eC.symm ⟨(eC w).1, h⟩))).1 else _) = z
            rw [dif_pos (eC w).2, show eC.symm ⟨(eC w).1, (eC w).2⟩ = w from eC.symm_apply_apply w,
              hw2, hzx]
        · have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
          set y := eD'.symm ⟨z, hzD⟩
          have hzy : (eD' y).1 = z := congrArg Subtype.val (eD'.apply_symm_apply ⟨z, hzD⟩)
          refine ⟨fun hS => ?_, fun ht => ?_⟩
          · have hy2 : y ∉ c2.1 := fun h => hS (hzy ▸ (hmemS_D c1 c2 y).mpr h)
            change (if h : z ∈ C then _ else
              c2.2.2.1 (eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩⟩)) = false
            rw [dif_neg hz]; exact (hv2'.2.2.1 y).1 hy2
          · simp only [glue, hz, ↓reduceDIte] at ht
            obtain ⟨w, hw1, hw2⟩ := (hv2'.2.2.1 y).2 ht
            have hwC : (eD' w).1 ∉ C := (Finset.mem_sdiff.mp (eD' w).2).2
            refine ⟨(eD' w).1, (hmemS_D c1 c2 w).not.mpr hw1, ?_⟩
            change (if h : (eD' w).1 ∈ C then _ else
              (eD' (c2.2.1
                (eD'.symm ⟨(eD' w).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))).1) = z
            rw [dif_neg hwC,
              show eD'.symm ⟨(eD' w).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩⟩ = w from
                eD'.symm_apply_apply w, hw2, hzy]
      · by_cases hz : z ∈ C
        · set x := eC.symm ⟨z, hz⟩
          have hzx : (eC x).1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, hz⟩)
          have hiff : (z ∉ (glue (c1, c2)).1 ∧
              (glue (c1, c2)).2.2.1 ((glue (c1, c2)).2.1 z) = false) ↔
              (x ∉ c1.1 ∧ c1.2.2.1 (c1.2.1 x) = false) := by
            have hSiff : z ∈ (glue (c1, c2)).1 ↔ x ∈ c1.1 := by rw [← hzx]; exact hmemS_C c1 c2 x
            simp [hSiff, glue, hz, (eC (c1.2.1 x)).2, x]
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · simp only [glue, hz, ↓reduceDIte]
            exact (hmemS_C c1 c2 _).mpr ((hv1'.2.2.2 x).1 (hiff.mp hc))
          · change (if h : z ∈ C then (eC (c1.2.2.2 (eC.symm ⟨z, h⟩))).1 else _) = z
            rw [dif_pos hz, (hv1'.2.2.2 x).2 (hiff.not.mp hc), hzx]
        · have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
          set y := eD'.symm ⟨z, hzD⟩
          have hzy : (eD' y).1 = z := congrArg Subtype.val (eD'.apply_symm_apply ⟨z, hzD⟩)
          have hWC : (eD' (c2.2.1 y)).1 ∉ C := (Finset.mem_sdiff.mp (eD' _).2).2
          have hiff : (z ∉ (glue (c1, c2)).1 ∧
              (glue (c1, c2)).2.2.1 ((glue (c1, c2)).2.1 z) = false) ↔
              (y ∉ c2.1 ∧ c2.2.2.1 (c2.2.1 y) = false) := by
            have hSiff : z ∈ (glue (c1, c2)).1 ↔ y ∈ c2.1 := by rw [← hzy]; exact hmemS_D c1 c2 y
            simp [hSiff, glue, hz, hWC, y]
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · simp only [glue, hz, ↓reduceDIte]
            exact (hmemS_D c1 c2 _).mpr ((hv2'.2.2.2 y).1 (hiff.mp hc))
          · change (if h : z ∈ C then _ else
              (eD' (c2.2.2.2 (eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩⟩))).1) = z
            rw [dif_neg hz, (hv2'.2.2.2 y).2 (hiff.not.mp hc), hzy]
    · intro z
      constructor
      · intro hz
        have hpath := hconn1 (eC.symm ⟨z, hz⟩)
        have hlift : ∀ a b, Relation.ReflTransGen (cfgAdj c1) a b →
            Relation.ReflTransGen (cfgAdj (glue (c1, c2))) (eC a).1 (eC b).1 := by
          intro a b hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact ih.tail (hadj_C c1 c2 _ _ hstep)
        have hres := hlift 0 (eC.symm ⟨z, hz⟩) hpath
        simpa [heC0] using hres
      · intro hpath
        have hstay : ∀ a b, Relation.ReflTransGen (cfgAdj (glue (c1, c2))) a b →
            (a ∈ C ↔ b ∈ C) := by
          intro a b hab
          induction hab with
          | refl => exact Iff.rfl
          | tail _ hstep ih => exact ih.trans (hadj_stay c1 c2 hstep)
        exact (hstay 0 z hpath).mp h0
  · rintro ⟨c1, c2⟩ _ ⟨d1, d2⟩ _ heq
    have hS : (glue (c1, c2)).1 = (glue (d1, d2)).1 := congrArg Prod.fst heq
    have hW : (glue (c1, c2)).2.1 = (glue (d1, d2)).2.1 := congrArg (fun c => c.2.1) heq
    have ht : (glue (c1, c2)).2.2.1 = (glue (d1, d2)).2.2.1 := congrArg (fun c => c.2.2.1) heq
    have hU : (glue (c1, c2)).2.2.2 = (glue (d1, d2)).2.2.2 := congrArg (fun c => c.2.2.2) heq
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext x; rw [← hmemS_C c1 c2, hS, hmemS_C d1 d2]
    · funext x
      have h := congrFun hW (eC x).1
      simp only [glue, (eC x).2, ↓reduceDIte] at h
      have hs : eC.symm ⟨(eC x).1, (eC x).2⟩ = x := eC.symm_apply_apply x
      rw [hs] at h
      exact eC.injective (Subtype.ext h)
    · funext x
      have h := congrFun ht (eC x).1
      simpa [glue, (eC x).2] using h
    · funext x
      have h := congrFun hU (eC x).1
      simp only [glue, (eC x).2, ↓reduceDIte] at h
      have hs : eC.symm ⟨(eC x).1, (eC x).2⟩ = x := eC.symm_apply_apply x
      rw [hs] at h
      exact eC.injective (Subtype.ext h)
    · ext y; rw [← hmemS_D c1 c2, hS, hmemS_D d1 d2]
    · funext y
      have hn : (eD' y).1 ∉ C := (Finset.mem_sdiff.mp (eD' y).2).2
      have h := congrFun hW (eD' y).1
      simp only [glue, hn, ↓reduceDIte] at h
      have hs : eD'.symm ⟨(eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩ = y :=
        eD'.symm_apply_apply y
      rw [hs] at h
      exact eD'.injective (Subtype.ext h)
    · funext y
      have hn : (eD' y).1 ∉ C := (Finset.mem_sdiff.mp (eD' y).2).2
      have h := congrFun ht (eD' y).1
      simp only [glue, hn, ↓reduceDIte] at h
      have hs : eD'.symm ⟨(eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩ = y :=
        eD'.symm_apply_apply y
      simpa [hs] using h
    · funext y
      have hn : (eD' y).1 ∉ C := (Finset.mem_sdiff.mp (eD' y).2).2
      have h := congrFun hU (eD' y).1
      simp only [glue, hn, ↓reduceDIte] at h
      have hs : eD'.symm ⟨(eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩ = y :=
        eD'.symm_apply_apply y
      rw [hs] at h
      exact eD'.injective (Subtype.ext h)
  · intro cfg hcfg
    obtain ⟨hv, hcomp⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hcfg
    have hv' := ((@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mp hv).2
    have hclosed : ∀ u v, cfgAdj cfg u v → (u ∈ C ↔ v ∈ C) := by
      intro u v huv
      simp only [hcomp]
      exact ⟨fun h => h.tail huv, fun h => h.tail (cfgAdj_symm cfg huv)⟩
    have hWC : ∀ z, z ∈ C ↔ cfg.2.1 z ∈ C := by
      intro z
      by_cases hz : z ∈ cfg.1
      · rw [(hv'.2.1 z).1 hz]
      · exact hclosed z (cfg.2.1 z) (Or.inl ⟨hz, rfl⟩)
    have hUC : ∀ z, z ∈ C ↔ cfg.2.2.2 z ∈ C := by
      intro z
      by_cases hc : z ∉ cfg.1 ∧ cfg.2.2.1 (cfg.2.1 z) = false
      · exact hclosed z (cfg.2.2.2 z) (Or.inr (Or.inr (Or.inl ⟨hc.1, hc.2, rfl⟩)))
      · rw [(hv'.2.2.2 z).2 hc]
    let c1 : HannaCfg (j + 1) :=
      (Finset.univ.filter fun x => (eC x).1 ∈ cfg.1,
       fun x => eC.symm ⟨cfg.2.1 (eC x).1, (hWC _).mp (eC x).2⟩,
       fun x => cfg.2.2.1 (eC x).1,
       fun x => eC.symm ⟨cfg.2.2.2 (eC x).1, (hUC _).mp (eC x).2⟩)
    let c2 : HannaCfg (r + 1) :=
      (Finset.univ.filter fun y => (eD' y).1 ∈ cfg.1,
       fun y => eD'.symm ⟨cfg.2.1 (eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
         (hWC _).not.mp (Finset.mem_sdiff.mp (eD' y).2).2⟩⟩,
       fun y => cfg.2.2.1 (eD' y).1,
       fun y => eD'.symm ⟨cfg.2.2.2 (eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
         (hUC _).not.mp (Finset.mem_sdiff.mp (eD' y).2).2⟩⟩)
    have hglue : glue (c1, c2) = cfg := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · ext z
        simp only [glue, c1, c2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) <;> assumption
        · intro hz
          by_cases hzC : z ∈ C
          · exact Or.inl ⟨eC.symm ⟨z, hzC⟩, by simpa using hz, by simp⟩
          · exact Or.inr ⟨eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩⟩,
              by simpa using hz, by simp⟩
      · funext z; by_cases hzC : z ∈ C <;> simp [glue, c1, c2, hzC]
      · funext z; by_cases hzC : z ∈ C <;> simp [glue, c1, c2, hzC]
      · funext z; by_cases hzC : z ∈ C <;> simp [glue, c1, c2, hzC]
    refine ⟨(c1, c2), Finset.mem_product.mpr ⟨?_, ?_⟩, hglue⟩
    · refine (@Finset.mem_filter _ isConnCfg (Classical.decPred _) _ _).mpr
        ⟨(@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hne1 : c1.1.Nonempty := by
          by_cases h0S : (0 : Fin (n + 1)) ∈ cfg.1
          · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [heC0] using h0S⟩⟩
          · have hW0 : cfg.2.1 0 ∈ C := (hWC 0).mp h0
            exact ⟨eC.symm ⟨cfg.2.1 0, hW0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (hv'.2.1 0).2 h0S⟩⟩
        refine ⟨hne1, fun x => ?_, fun x => ?_, fun x => ?_⟩
        · simp only [c1, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => ?_, fun h => by simpa using (hv'.2.1 _).2 h⟩
          exact eC.injective (by simp [(hv'.2.1 _).1 h])
        · simp only [c1, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => (hv'.2.2.1 _).1 h, fun h => ?_⟩
          obtain ⟨w, hw1, hw2⟩ := (hv'.2.2.1 _).2 h
          have hwC : w ∈ C := (hWC w).mpr (hw2 ▸ (eC x).2)
          exact ⟨eC.symm ⟨w, hwC⟩, by simpa using hw1, eC.injective (by simp [hw2])⟩
        · simp only [c1, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact ⟨fun h => (hv'.2.2.2 _).1 h,
            fun h => eC.injective (by simp [(hv'.2.2.2 _).2 h])⟩
      · intro x
        have hpath : Relation.ReflTransGen (cfgAdj cfg) (eC 0).1 (eC x).1 := by
          rw [heC0]; exact (hcomp (eC x).1).mp (eC x).2
        have hdown : ∀ a b, Relation.ReflTransGen (cfgAdj cfg) a b →
            ∀ (ha : a ∈ C) (hb : b ∈ C),
              Relation.ReflTransGen (cfgAdj c1) (eC.symm ⟨a, ha⟩) (eC.symm ⟨b, hb⟩) := by
          intro a b hab
          induction hab with
          | refl => intro _ _; exact Relation.ReflTransGen.refl
          | tail hprev hstep ih =>
            intro ha hb
            have hm : _ ∈ C := (hclosed _ _ hstep).mpr hb
            refine (ih ha hm).tail ?_
            rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨by simpa [c1] using h1, eC.injective (by simp [c1, h2])⟩
            · exact Or.inr (Or.inl ⟨by simpa [c1] using h1, eC.injective (by simp [c1, h2])⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by simpa [c1] using h1, by simpa [c1] using h2,
                eC.injective (by simp [c1, h3])⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by simpa [c1] using h1, by simpa [c1] using h2,
                eC.injective (by simp [c1, h3])⟩))
        simpa using hdown (eC 0).1 (eC x).1 hpath (eC 0).2 (eC x).2
    · refine (@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
      have hne2 : c2.1.Nonempty := by
        let d0 := (eD' 0).1
        have hd0 : d0 ∉ C := (Finset.mem_sdiff.mp (eD' 0).2).2
        by_cases hS : d0 ∈ cfg.1
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
        · have hWd : cfg.2.1 d0 ∈ D :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hWC d0).not.mp hd0⟩
          exact ⟨eD'.symm ⟨cfg.2.1 d0, hWd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (hv'.2.1 d0).2 hS⟩⟩
      refine ⟨hne2, fun y => ?_, fun y => ?_, fun y => ?_⟩
      · simp only [c2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => eD'.injective (by simp [(hv'.2.1 _).1 h]),
          fun h => by simpa using (hv'.2.1 _).2 h⟩
      · simp only [c2, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => (hv'.2.2.1 _).1 h, fun h => ?_⟩
        obtain ⟨w, hw1, hw2⟩ := (hv'.2.2.1 _).2 h
        have hwD : w ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
          fun hwC => (Finset.mem_sdiff.mp (eD' y).2).2 (hw2 ▸ (hWC w).mp hwC)⟩
        exact ⟨eD'.symm ⟨w, hwD⟩, by simpa using hw1, eD'.injective (by simp [hw2])⟩
      · simp only [c2, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact ⟨fun h => (hv'.2.2.2 _).1 h,
          fun h => eD'.injective (by simp [(hv'.2.2.2 _).2 h])⟩
  · rintro ⟨c1, c2⟩ _
    have hdisj : Disjoint (c1.1.image fun x => (eC x).1) (c2.1.image fun y => (eD' y).1) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, _, heq⟩
      exact (Finset.mem_sdiff.mp (eD' y).2).2 (heq ▸ (eC x).2)
    have hinjC : Set.InjOn (fun x : Fin (j + 1) => (eC x).1) c1.1 :=
      fun _ _ _ _ h => eC.injective (Subtype.ext h)
    have hinjD : Set.InjOn (fun y : Fin (r + 1) => (eD' y).1) c2.1 :=
      fun _ _ _ _ h => eD'.injective (Subtype.ext h)
    simp only [cfgWeight]
    have hS1 : (glue (c1, c2)).1 =
        c1.1.image (fun x => (eC x).1) ∪ c2.1.image (fun y => (eD' y).1) := rfl
    rw [hS1]
    rw [Finset.prod_union hdisj, Finset.prod_image hinjC, Finset.prod_image hinjD]
    congr 1
    · refine Finset.prod_congr rfl fun s _ => ?_
      have hsC : (eC s).1 ∈ C := (eC s).2
      have htag : (glue (c1, c2)).2.2.1 (eC s).1 = c1.2.2.1 s := by simp [glue, hsC]
      rw [htag]
      split_ifs
      · congr 1
        have hzC_of : ∀ z, (glue (c1, c2)).2.1 z = (eC s).1 → z ∈ C := fun z hW => by
          by_cases hzC : z ∈ C; · exact hzC
          · simp only [glue, hzC, ↓reduceDIte] at hW
            exact absurd (hW ▸ hsC) (Finset.mem_sdiff.mp (eD' _).2).2
        symm
        refine Finset.card_bij
          (fun z hz => eC.symm ⟨z, hzC_of z (Finset.mem_filter.mp hz).2.2⟩) ?_ ?_ ?_
        · intro z hz
          obtain ⟨_, hS, hW⟩ := Finset.mem_filter.mp hz
          have hzC : z ∈ C := by
            by_cases h : z ∈ C; · exact h
            · simp only [glue, h, ↓reduceDIte] at hW
              exact absurd (hW ▸ hsC) (Finset.mem_sdiff.mp (eD' _).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro hm; apply hS; rw [← hS1]; simpa using (hmemS_C c1 c2 (eC.symm ⟨z, hzC⟩)).mpr hm
          · simp only [glue, hzC, ↓reduceDIte] at hW
            exact eC.injective (Subtype.ext hW)
        · intro z₁ _ z₂ _ h
          have := congrArg (fun x => (eC x).1) h
          simpa using this
        · intro x hx
          obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
          exact ⟨(eC x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmemS_C c1 c2 x).not.mpr hx1, by simp [glue, (eC x).2, hx2]⟩, by simp⟩
      · rw [Finset.prod_union hdisj, Finset.prod_image hinjC, Finset.prod_image hinjD]
        have hcross : ∏ t ∈ c2.1,
            aComb (Finset.univ.filter fun z : Fin (n + 1) =>
              z ∉ (glue (c1, c2)).1 ∧ (glue (c1, c2)).2.1 z = (eC s).1 ∧
                (glue (c1, c2)).2.2.2 z = (eD' t).1).card = 1 := by
          refine Finset.prod_eq_one fun t _ => ?_
          have hemp : (Finset.univ.filter fun z : Fin (n + 1) =>
              z ∉ (glue (c1, c2)).1 ∧ (glue (c1, c2)).2.1 z = (eC s).1 ∧
                (glue (c1, c2)).2.2.2 z = (eD' t).1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            obtain ⟨_, _, hW, hU⟩ := Finset.mem_filter.mp hz
            by_cases hzC : z ∈ C
            · simp only [glue, hzC, ↓reduceDIte] at hU
              exact (Finset.mem_sdiff.mp (eD' t).2).2 (hU ▸ (eC _).2)
            · simp only [glue, hzC, ↓reduceDIte] at hW
              exact (Finset.mem_sdiff.mp (eD' _).2).2 (hW ▸ hsC)
          rw [hemp, Finset.card_empty]; rfl
        rw [hcross, mul_one]
        refine Finset.prod_congr rfl fun t _ => ?_
        congr 1
        have hzC_of : ∀ z, (glue (c1, c2)).2.1 z = (eC s).1 → z ∈ C := fun z hW => by
          by_cases hzC : z ∈ C; · exact hzC
          · simp only [glue, hzC, ↓reduceDIte] at hW
            exact absurd (hW ▸ hsC) (Finset.mem_sdiff.mp (eD' _).2).2
        symm
        refine Finset.card_bij
          (fun z hz => eC.symm ⟨z, hzC_of z (Finset.mem_filter.mp hz).2.2.1⟩) ?_ ?_ ?_
        · intro z hz
          obtain ⟨_, hS, hW, hU⟩ := Finset.mem_filter.mp hz
          have hzC : z ∈ C := by
            by_cases h : z ∈ C; · exact h
            · simp only [glue, h, ↓reduceDIte] at hW
              exact absurd (hW ▸ hsC) (Finset.mem_sdiff.mp (eD' _).2).2
          simp only [glue, hzC, ↓reduceDIte] at hW hU
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hm => hS (by rw [← hS1]; simpa using (hmemS_C c1 c2 (eC.symm ⟨z, hzC⟩)).mpr hm),
            eC.injective (Subtype.ext hW), eC.injective (Subtype.ext hU)⟩
        · intro z₁ _ z₂ _ h
          have := congrArg (fun x => (eC x).1) h
          simpa using this
        · intro x hx
          obtain ⟨_, hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
          exact ⟨(eC x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmemS_C c1 c2 x).not.mpr hx1, by simp [glue, (eC x).2, hx2],
            by simp [glue, (eC x).2, hx3]⟩, by simp⟩
    · refine Finset.prod_congr rfl fun s _ => ?_
      have hsC : (eD' s).1 ∉ C := (Finset.mem_sdiff.mp (eD' s).2).2
      have hss : eD'.symm ⟨(eD' s).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsC⟩⟩ = s :=
        eD'.symm_apply_apply s
      have htag : (glue (c1, c2)).2.2.1 (eD' s).1 = c2.2.2.1 s := by simp [glue, hsC, hss]
      rw [htag]
      split_ifs
      · congr 1
        have hzD_of : ∀ z, (glue (c1, c2)).2.1 z = (eD' s).1 → z ∉ C := fun z hW hzC => by
          simp only [glue, hzC, ↓reduceDIte] at hW; exact hsC (hW ▸ (eC _).2)
        symm
        refine Finset.card_bij (fun z hz => eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
          hzD_of z (Finset.mem_filter.mp hz).2.2⟩⟩) ?_ ?_ ?_
        · intro z hz
          obtain ⟨_, hS, hW⟩ := Finset.mem_filter.mp hz
          have hzC : z ∉ C := fun h => by
            simp only [glue, h, ↓reduceDIte] at hW; exact hsC (hW ▸ (eC _).2)
          simp only [glue, hzC, ↓reduceDIte] at hW
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hm => hS (by rw [← hS1]; simpa using (hmemS_D c1 c2 _).mpr hm),
            eD'.injective (Subtype.ext hW)⟩
        · intro z₁ _ z₂ _ h
          have := congrArg (fun y => (eD' y).1) h
          simpa using this
        · intro y hy
          obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
          have hyC : (eD' y).1 ∉ C := (Finset.mem_sdiff.mp (eD' y).2).2
          have hyy : eD'.symm ⟨(eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩⟩ = y :=
            eD'.symm_apply_apply y
          exact ⟨(eD' y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmemS_D c1 c2 y).not.mpr hy1, by simp [glue, hyC, hyy, hy2]⟩, hyy⟩
      · rw [Finset.prod_union hdisj, Finset.prod_image hinjC, Finset.prod_image hinjD]
        have hcross : ∏ t ∈ c1.1,
            aComb (Finset.univ.filter fun z : Fin (n + 1) =>
              z ∉ (glue (c1, c2)).1 ∧ (glue (c1, c2)).2.1 z = (eD' s).1 ∧
                (glue (c1, c2)).2.2.2 z = (eC t).1).card = 1 := by
          refine Finset.prod_eq_one fun t _ => ?_
          have hemp : (Finset.univ.filter fun z : Fin (n + 1) =>
              z ∉ (glue (c1, c2)).1 ∧ (glue (c1, c2)).2.1 z = (eD' s).1 ∧
                (glue (c1, c2)).2.2.2 z = (eC t).1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            obtain ⟨_, _, hW, hU⟩ := Finset.mem_filter.mp hz
            by_cases hzC : z ∈ C
            · simp only [glue, hzC, ↓reduceDIte] at hW; exact hsC (hW ▸ (eC _).2)
            · simp only [glue, hzC, ↓reduceDIte] at hU
              exact (Finset.mem_sdiff.mp (eD' _).2).2 (hU ▸ (eC t).2)
          rw [hemp, Finset.card_empty]; rfl
        rw [hcross, one_mul]
        refine Finset.prod_congr rfl fun t _ => ?_
        congr 1
        have hzD_of : ∀ z, (glue (c1, c2)).2.1 z = (eD' s).1 → z ∉ C := fun z hW hzC => by
          simp only [glue, hzC, ↓reduceDIte] at hW; exact hsC (hW ▸ (eC _).2)
        symm
        refine Finset.card_bij (fun z hz => eD'.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
          hzD_of z (Finset.mem_filter.mp hz).2.2.1⟩⟩) ?_ ?_ ?_
        · intro z hz
          obtain ⟨_, hS, hW, hU⟩ := Finset.mem_filter.mp hz
          have hzC : z ∉ C := fun h => by
            simp only [glue, h, ↓reduceDIte] at hW; exact hsC (hW ▸ (eC _).2)
          simp only [glue, hzC, ↓reduceDIte] at hW hU
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hm => hS (by rw [← hS1]; simpa using (hmemS_D c1 c2 _).mpr hm),
            eD'.injective (Subtype.ext hW), eD'.injective (Subtype.ext hU)⟩
        · intro z₁ _ z₂ _ h
          have := congrArg (fun y => (eD' y).1) h
          simpa using this
        · intro y hy
          obtain ⟨_, hy1, hy2, hy3⟩ := Finset.mem_filter.mp hy
          have hyC : (eD' y).1 ∉ C := (Finset.mem_sdiff.mp (eD' y).2).2
          have hyy : eD'.symm ⟨(eD' y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩⟩ = y :=
            eD'.symm_apply_apply y
          exact ⟨(eD' y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmemS_D c1 c2 y).not.mpr hy1, by simp [glue, hyC, hyy, hy2],
            by simp [glue, hyC, hyy, hy3]⟩, hyy⟩

private theorem aComb_exp_rec (n : ℕ) :
    aComb (n + 1) =
      lComb (n + 1) + ∑ j ∈ Finset.range n, Nat.choose n j * lComb (j + 1) * aComb (n - j) := by
  have hpart :
      aComb (n + 1) =
      ∑ C ∈ Finset.univ.powerset.filter (fun C : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ C),
        ∑ cfg ∈ @Finset.filter _ (fun c : HannaCfg (n + 1) =>
            ∀ x, x ∈ C ↔ Relation.ReflTransGen (cfgAdj c) 0 x)
            (Classical.decPred _) (validCfgs (n + 1)),
          cfgWeight aComb lComb cfg := by
    rw [aComb_succ, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext cfg
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      refine ⟨fun h => ⟨@Finset.filter _ (fun x => Relation.ReflTransGen (cfgAdj cfg) 0 x)
        (Classical.decPred _) Finset.univ, ?_, ?_⟩, fun ⟨_, _, h⟩ =>
        h.1⟩
      · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ 0, Relation.ReflTransGen.refl⟩
      · refine ⟨h, fun x => ?_⟩
        simp [@Finset.mem_filter _ (fun y => Relation.ReflTransGen (cfgAdj cfg) 0 y)
          (Classical.decPred _) Finset.univ x]
    · intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun cfg h₁ h₂ => ?_
      have hc₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h₁).2
      have hc₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h₂).2
      exact hne (Finset.ext fun x => (hc₁ x).trans (hc₂ x).symm)
  rw [hpart]
  have herase :
      Finset.univ.powerset.filter (fun C : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ C) =
        insert Finset.univ
          ((Finset.univ.erase (0 : Fin (n + 1))).powerset.erase (Finset.univ.erase 0) |>.image
            (insert 0)) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · intro h0
      by_cases hC : C = Finset.univ
      · exact Or.inl hC
      · refine Or.inr ⟨C.erase 0, ⟨fun he => hC ?_, Finset.erase_subset_erase 0
          (Finset.subset_univ C)⟩, Finset.insert_erase h0⟩
        have := congrArg (insert (0 : Fin (n + 1))) he
        simpa [Finset.insert_erase h0] using this
    · rintro (rfl | ⟨B, _, rfl⟩)
      · exact Finset.mem_univ 0
      · exact Finset.mem_insert_self 0 B
  have hnotmem : (Finset.univ : Finset (Fin (n + 1))) ∉
      ((Finset.univ.erase (0 : Fin (n + 1))).powerset.erase (Finset.univ.erase 0)).image
        (insert 0) := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_powerset, not_exists, not_and]
    rintro B ⟨hne, hsub⟩ heq
    apply hne
    ext x
    refine ⟨fun hx => hsub hx, fun hx => ?_⟩
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hmem : x ∈ insert (0 : Fin (n + 1)) B := heq.symm ▸ Finset.mem_univ x
    exact (Finset.mem_insert.mp hmem).resolve_left hx0
  rw [herase, Finset.sum_insert hnotmem]
  congr 1
  · rw [lComb_succ]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext cfg
    have := @Finset.mem_filter _ (fun c : HannaCfg (n + 1) =>
      ∀ x, x ∈ (Finset.univ : Finset (Fin (n + 1))) ↔ Relation.ReflTransGen (cfgAdj c) 0 x)
      (Classical.decPred _) (validCfgs (n + 1)) cfg
    have := @Finset.mem_filter _ isConnCfg (Classical.decPred _) (validCfgs (n + 1)) cfg
    simp_all [isConnCfg]
  · set U0 : Finset (Fin (n + 1)) := Finset.univ.erase 0
    have hU0card : U0.card = n := by simp [U0]
    have hinj : Set.InjOn (insert (0 : Fin (n + 1)))
        (U0.powerset.erase U0 : Set (Finset (Fin (n + 1)))) := by
      intro B₁ h₁ B₂ h₂ heq
      have hn₁ : (0 : Fin (n + 1)) ∉ B₁ := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_erase.mp h₁).2) h)).1 rfl
      have hn₂ : (0 : Fin (n + 1)) ∉ B₂ := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_erase.mp h₂).2) h)).1 rfl
      have := congrArg (fun S => S.erase 0) heq
      simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using this
    rw [Finset.sum_image hinj]
    have heval : ∀ B ∈ U0.powerset.erase U0,
        ∑ cfg ∈ @Finset.filter _ (fun c : HannaCfg (n + 1) =>
            ∀ x, x ∈ insert 0 B ↔ Relation.ReflTransGen (cfgAdj c) 0 x)
            (Classical.decPred _) (validCfgs (n + 1)),
          cfgWeight aComb lComb cfg =
        lComb (B.card + 1) * aComb (n - B.card) := by
      intro B hB
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hB
      have hsub' : B ⊆ U0 := Finset.mem_powerset.mp hsub
      have hn0 : (0 : Fin (n + 1)) ∉ B := fun h => (Finset.mem_erase.mp (hsub' h)).1 rfl
      have hlt : B.card < n := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩); omega
      have hcard : (insert 0 B).card = B.card + 1 := Finset.card_insert_of_notMem hn0
      rw [comp_split_card n (insert 0 B) (Finset.mem_insert_self 0 B) (by omega), hcard]
      have hsub2 : n + 1 - (B.card + 1) = n - B.card := by omega
      rw [hsub2]
    rw [Finset.sum_congr rfl heval]
    have hbu : U0.powerset.erase U0 = (Finset.range n).biUnion (fun j => U0.powersetCard j) := by
      ext B
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      refine ⟨fun ⟨hne, hsub⟩ => ⟨B.card, (by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩); omega),
          hsub, rfl⟩,
        fun ⟨j, hj, hsub, hc⟩ => ⟨fun he => by rw [he, hU0card] at hc; omega, hsub⟩⟩
    rw [hbu, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2],
        Finset.sum_const, Finset.card_powersetCard, hU0card, smul_eq_mul, ← mul_assoc]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun B h₁ h₂ =>
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)

private theorem genHannaSeq_eq_aComb :
    ∀ n : ℕ, genHannaSeq 1 1 [] n = (aComb n : ℤ) ∧ genHannaLog 1 1 [] n = (lComb n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have ha : genHannaSeq 1 1 [] (m + 1) = (aComb (m + 1) : ℤ) := by
        rw [genHannaSeq_rec, aComb_rec]
        have h0 : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h0, Finset.sum_insert (by simp)]
        have hz : (Nat.choose (m + 1) 0 : ℤ) * genHannaBranch 1 1 [] 0 (m + 1 - 0) = 0 := by
          simp [genHannaBranch, hurwitzPow, hurwitzOne]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        congr 1
        refine hurwitzPow_congr (fun j hj => ?_) k (m + 1 - k) le_rfl
        have hjm : j < m + 1 := by omega
        simp only [hurwitzAdd, hurwitzSmul, one_mul, polyHurwitz, List.getD_nil, mul_zero,
          ite_self, add_zero]
        congr 1
        · exact hurwitzPow_congr (fun i hi => (ih i (by omega)).1) k j le_rfl
        · cases j with
          | zero => rfl
          | succ r => simp [(ih (r + 1) hjm).2]
      refine ⟨ha, ?_⟩
      rw [genHannaLog, hurwitzLog_mul_self _ (genHannaSeq_zero 1 1 []), ha]
      have hexp : (aComb (m + 1) : ℤ) = (lComb (m + 1) : ℤ) +
          ∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) * (lComb (j + 1) : ℤ) *
            (aComb (m - j) : ℤ) := by
        exact_mod_cast aComb_exp_rec m
      have hsum : ∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) *
          hurwitzLog (genHannaSeq 1 1 []) (j + 1) * genHannaSeq 1 1 [] (m - j) =
          ∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) * (lComb (j + 1) : ℤ) *
            (aComb (m - j) : ℤ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        rw [← genHannaLog, (ih (j + 1) (by omega)).2, (ih (m - j) (by omega)).1]
      rw [hsum, hexp]; ring

private theorem a386645_coe (n : ℕ) : (a386645 n : ℤ) = genHannaSeq 1 1 [] n := by
  simp [a386645, (genHannaSeq_eq_aComb n).1]

private theorem a386645Log_coe (n : ℕ) : (a386645Log n : ℤ) = genHannaLog 1 1 [] n := by
  simp [a386645Log, (genHannaSeq_eq_aComb n).2]

private theorem a386645_eq_aComb (n : ℕ) : a386645 n = aComb n := by
  exact_mod_cast (a386645_coe n).trans (genHannaSeq_eq_aComb n).1

private theorem a386645Log_eq_lComb (n : ℕ) : a386645Log n = lComb n := by
  exact_mod_cast (a386645Log_coe n).trans (genHannaSeq_eq_aComb n).2

private theorem a386645_isEgf : IsA386645Egf (natEgf a386645) := by
  have heq : natEgf a386645 = intEgf (genHannaSeq 1 1 []) := by
    ext n; simp [natEgf, intEgf, ← a386645_coe]
  rw [heq, isA386645Egf_iff_gen]
  exact intEgf_isGenHannaEgf 1 1 []

/-- There is a unique sequence `a : Nat -> Nat` whose exponential generating function `natEgf a`
satisfies the defining equation `IsA386645Egf` of OEIS A386645, namely `a386645`. -/
theorem existsUnique_a386645_seq : ∃! a : ℕ → ℕ, IsA386645Egf (natEgf a) := by
  refine ⟨a386645, a386645_isEgf, fun a ha => ?_⟩
  have huniq := (existsUnique_genHannaEgf 1 1 []).unique
    ((isA386645Egf_iff_gen _).mp ha) ((isA386645Egf_iff_gen _).mp a386645_isEgf)
  funext n
  have hc := congrArg (PowerSeries.coeff n) huniq
  simp only [natEgf, PowerSeries.coeff_mk] at hc
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (a n : ℚ) = (a386645 n : ℚ) := (div_left_inj' hfn).mp hc
  exact_mod_cast hq

private theorem lComb_singleton_lower (n : ℕ) :
    (n + 2) * (aComb (n + 1) + lComb (n + 1)) ≤ lComb (n + 2) := by
  rw [lComb_succ (n + 1)]
  let cfgs0 : Fin (n + 2) → HannaCfg (n + 2) := fun s =>
    ({s}, fun _ => s, fun _ => false, fun x => if x = s then s else s)
  let cfgs1 : Fin (n + 2) → HannaCfg (n + 2) := fun s =>
    ({s}, fun _ => s, fun x => if x = s then true else false, fun x => x)
  let S0 : Finset (HannaCfg (n + 2)) := Finset.univ.image cfgs0
  let S1 : Finset (HannaCfg (n + 2)) := Finset.univ.image cfgs1
  let conn := @Finset.filter _ isConnCfg (Classical.decPred _) (validCfgs (n + 2))
  have hcard_ne : ∀ s : Fin (n + 2),
      (Finset.univ.filter fun y : Fin (n + 2) =>
        y ∉ ({s} : Finset (Fin (n + 2)))).card = n + 1 := by
    intro s
    have heq : (Finset.univ.filter fun y : Fin (n + 2) => y ∉ ({s} : Finset (Fin (n + 2)))) =
        Finset.univ.erase s := by ext y; simp
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    omega
  have hex_ne : ∀ s : Fin (n + 2), ∃ y : Fin (n + 2), y ≠ s := by
    intro s
    have hpos : 0 < (Finset.univ.erase s).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (Finset.mem_erase.mp hy).1⟩
  have hsub0 : S0 ⊆ conn := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
    refine (@Finset.mem_filter _ isConnCfg (Classical.decPred _) _ _).mpr
      ⟨(@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨Finset.singleton_nonempty s,
        fun x => ⟨fun hx => (Finset.mem_singleton.mp hx).symm,
          fun _ => Finset.mem_singleton_self s⟩,
        fun x => by simp [cfgs0],
        fun x => ⟨fun _ => by simp [cfgs0], fun h => ?_⟩⟩
      by_cases hxs : x = s
      · simp [cfgs0, hxs]
      · exact absurd ⟨Finset.notMem_singleton.mpr hxs, rfl⟩ h
    · intro x
      have h0s : Relation.ReflTransGen (cfgAdj (cfgs0 s)) 0 s := by
        by_cases h0 : (0 : Fin (n + 2)) = s
        · subst h0; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl ⟨by simp [cfgs0, h0], rfl⟩)
      by_cases hxs : x = s
      · subst hxs; exact h0s
      · exact h0s.tail (Or.inr (Or.inl ⟨by simp [cfgs0, hxs], rfl⟩))
  have hsub1 : S1 ⊆ conn := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
    refine (@Finset.mem_filter _ isConnCfg (Classical.decPred _) _ _).mpr
      ⟨(@Finset.mem_filter _ isValidCfg (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨Finset.singleton_nonempty s,
        fun x => ⟨fun hx => (Finset.mem_singleton.mp hx).symm,
          fun _ => Finset.mem_singleton_self s⟩,
        fun x => ⟨?_, ?_⟩, fun x => ⟨?_, fun _ => rfl⟩⟩
      · intro hx; simp [cfgs1, Finset.notMem_singleton.mp hx]
      · intro htx
        have hxs : x = s := by
          by_contra hne; simp [cfgs1, hne] at htx
        subst hxs
        obtain ⟨y, hy⟩ := hex_ne x
        exact ⟨y, Finset.notMem_singleton.mpr hy, rfl⟩
      · rintro ⟨_, hf⟩; simp [cfgs1] at hf
    · intro x
      have h0s : Relation.ReflTransGen (cfgAdj (cfgs1 s)) 0 s := by
        by_cases h0 : (0 : Fin (n + 2)) = s
        · subst h0; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl ⟨by simp [cfgs1, h0], rfl⟩)
      by_cases hxs : x = s
      · subst hxs; exact h0s
      · exact h0s.tail (Or.inr (Or.inl ⟨by simp [cfgs1, hxs], rfl⟩))
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    rcases Finset.mem_image.mp hc0 with ⟨s0, _, rfl⟩
    rcases Finset.mem_image.mp hc1 with ⟨s1, _, heq⟩
    have ht := congrFun (congrArg (fun c => c.2.2.1) heq) s1
    simp [cfgs0, cfgs1] at ht
  calc (n + 2) * (aComb (n + 1) + lComb (n + 1))
      = (∑ s : Fin (n + 2), cfgWeight aComb lComb (cfgs0 s)) +
          ∑ s : Fin (n + 2), cfgWeight aComb lComb (cfgs1 s) := by
          have hcard_ne' : ∀ s : Fin (n + 2),
              (Finset.univ.filter fun y : Fin (n + 2) => ¬ y = s).card = n + 1 := by
            intro s; simpa only [Finset.mem_singleton] using hcard_ne s
          have hw0 : ∀ s : Fin (n + 2), cfgWeight aComb lComb (cfgs0 s) = aComb (n + 1) := by
            intro s; simp [cfgWeight, cfgs0, hcard_ne' s]
          have hw1 : ∀ s : Fin (n + 2), cfgWeight aComb lComb (cfgs1 s) = lComb (n + 1) := by
            intro s; simp [cfgWeight, cfgs1, hcard_ne' s]
          simp [hw0, hw1, mul_add]
    _ = ∑ c ∈ S0 ∪ S1, cfgWeight aComb lComb c := by
          have hi0 : ∑ c ∈ S0, cfgWeight aComb lComb c =
              ∑ s : Fin (n + 2), cfgWeight aComb lComb (cfgs0 s) :=
            Finset.sum_image fun s1 _ s2 _ h => Finset.singleton_injective (congrArg Prod.fst h)
          have hi1 : ∑ c ∈ S1, cfgWeight aComb lComb c =
              ∑ s : Fin (n + 2), cfgWeight aComb lComb (cfgs1 s) :=
            Finset.sum_image fun s1 _ s2 _ h => Finset.singleton_injective (congrArg Prod.fst h)
          rw [Finset.sum_union hdisj, hi0, hi1]
    _ ≤ ∑ c ∈ conn, cfgWeight aComb lComb c :=
          Finset.sum_le_sum_of_subset (Finset.union_subset hsub0 hsub1)

/-- Strict positivity, connected-species recursive inequality, and divergence (zero radius of
convergence) for OEIS A386645 and its Hurwitz logarithm `a386645Log`:
(1) `PowerSeries.logOf (natEgf a386645) = natEgf a386645Log`;
(2) `1 <= a386645 n` for all `n >= 0` and `1 <= a386645Log n` for all `n >= 1`;
(3) `n * (a386645 (n - 1) + a386645Log (n - 1)) <= a386645Log n` and
    `a386645Log n < a386645 n` for all `n >= 2`;
(4) for every `R : Rat`, `R^n <= a386645 n / n!` holds for all sufficiently large `n`. -/
theorem a386645_positivity_and_growth :
    PowerSeries.logOf (natEgf a386645) = natEgf a386645Log ∧
      (∀ n : ℕ, 1 ≤ a386645 n) ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ a386645Log n) ∧
      (∀ n : ℕ, 2 ≤ n →
        n * (a386645 (n - 1) + a386645Log (n - 1)) ≤ a386645Log n ∧
          a386645Log n < a386645 n) ∧
      (∀ R : ℚ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        R ^ n ≤ (a386645 n : ℚ) / (Nat.factorial n : ℚ)) := by
  have hlog : PowerSeries.logOf (natEgf a386645) = natEgf a386645Log := by
    have h1 : natEgf a386645 = intEgf (genHannaSeq 1 1 []) := by
      ext n; simp [natEgf, intEgf, ← a386645_coe]
    have h2 : natEgf a386645Log = intEgf (genHannaLog 1 1 []) := by
      ext n; simp [natEgf, intEgf, ← a386645Log_coe]
    rw [h1, h2, intEgf_log _ (genHannaSeq_zero 1 1 [])]; rfl
  have ha1 : aComb 1 = 1 := by
    exact_mod_cast (genHannaSeq_eq_aComb 1).1.symm.trans (genHannaSeq_one 1 1 [])
  have hl1 : lComb 1 = 1 := by
    exact_mod_cast (genHannaSeq_eq_aComb 1).2.symm.trans (genHannaLog_one 1 1 [])
  have hpos : ∀ n : ℕ, 1 ≤ aComb n ∧ (1 ≤ n → 1 ≤ lComb n) := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, fun h => absurd h (by omega)⟩
    | succ m ih =>
      cases m with
      | zero => exact ⟨by rw [ha1], fun _ => by rw [hl1]⟩
      | succ r =>
        have hl : 1 ≤ lComb (r + 2) := by
          have hlow := lComb_singleton_lower r
          have ha_prev := ih.1
          nlinarith
        have ha : 1 ≤ aComb (r + 2) := by
          rw [aComb_exp_rec (r + 1)]; exact le_trans hl (Nat.le_add_right _ _)
        exact ⟨ha, fun _ => hl⟩
  have hineq : ∀ n : ℕ, 2 ≤ n →
      n * (a386645 (n - 1) + a386645Log (n - 1)) ≤ a386645Log n ∧
        a386645Log n < a386645 n := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    simp only [a386645_eq_aComb, a386645Log_eq_lComb, show r + 2 - 1 = r + 1 by omega]
    refine ⟨lComb_singleton_lower r, ?_⟩
    rw [aComb_exp_rec (r + 1)]
    have h0mem : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have hterm : 1 ≤ Nat.choose (r + 1) 0 * lComb 1 * aComb (r + 1 - 0) := by
      simp [hl1, (hpos (r + 1)).1]
    have hsum : 1 ≤ ∑ j ∈ Finset.range (r + 1),
        Nat.choose (r + 1) j * lComb (j + 1) * aComb (r + 1 - j) :=
      le_trans hterm (Finset.single_le_sum
        (f := fun j => Nat.choose (r + 1) j * lComb (j + 1) * aComb (r + 1 - j))
        (fun _ _ => Nat.zero_le _) h0mem)
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hsum)
  refine ⟨hlog, fun n => a386645_eq_aComb n ▸ (hpos n).1,
    fun n hn => a386645Log_eq_lComb n ▸ (hpos n).2 hn, hineq, ?_⟩
  intro R
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ |R| ≤ (K : ℚ) := by
    obtain ⟨m, hm'⟩ := exists_nat_gt |R|; have hm : |R| ≤ (m : ℚ) := hm'.le
    exact ⟨max m 1, le_max_right _ _, le_trans hm (Nat.cast_le.mpr (le_max_left _ _))⟩
  have hpow_lb : ∀ m r : ℕ, r ≤ m → ((Nat.factorial m / Nat.factorial (m - r) : ℕ) : ℤ) ≤
      hurwitzPow (genHannaSeq 1 1 []) m r := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0; simp [hurwitzPow, hurwitzOne]
    | succ m ih =>
      intro r hr
      cases r with
      | zero =>
        rw [Nat.sub_zero, Nat.div_self (Nat.factorial_pos _), hurwitzPow_zero_at, genHannaSeq_zero]
        simp
      | succ s =>
        have hsm : s ≤ m := Nat.lt_succ_iff.mp hr
        have hnonneg : ∀ k j, 0 ≤ hurwitzPow (genHannaSeq 1 1 []) k j := by
          intro k
          induction k with
          | zero => intro j; cases j <;> simp [hurwitzPow, hurwitzOne]
          | succ k ihk =>
            intro j
            rw [hurwitzPow, hurwitzMul]
            refine Finset.sum_nonneg fun i _ => ?_
            have ha0 : 0 ≤ genHannaSeq 1 1 [] (j - i) := by rw [← a386645_coe]; positivity
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ihk i)) ha0
        rw [hurwitzPow, hurwitzMul]
        have hmem_s : s ∈ Finset.range (s + 1 + 1) := Finset.mem_range.mpr (by omega)
        have hsingle : (Nat.choose (s + 1) s : ℤ) * hurwitzPow (genHannaSeq 1 1 []) m s *
            genHannaSeq 1 1 [] 1 ≤
            ∑ i ∈ Finset.range (s + 1 + 1), (Nat.choose (s + 1) i : ℤ) *
              hurwitzPow (genHannaSeq 1 1 []) m i * genHannaSeq 1 1 [] (s + 1 - i) := by
          have := Finset.single_le_sum (f := fun i => (Nat.choose (s + 1) i : ℤ) *
              hurwitzPow (genHannaSeq 1 1 []) m i * genHannaSeq 1 1 [] (s + 1 - i))
            (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hnonneg m i))
              (by rw [← a386645_coe]; positivity)) hmem_s
          simpa using this
        rw [genHannaSeq_one, mul_one, Nat.choose_succ_self_right] at hsingle
        by_cases hsm' : s + 1 ≤ m
        · have hmem_s1 : s + 1 ∈ Finset.range (s + 1 + 1) := Finset.mem_range.mpr (by omega)
          have hpair : (Nat.choose (s + 1) s : ℤ) * hurwitzPow (genHannaSeq 1 1 []) m s *
              genHannaSeq 1 1 [] 1 +
              (Nat.choose (s + 1) (s + 1) : ℤ) * hurwitzPow (genHannaSeq 1 1 []) m (s + 1) *
              genHannaSeq 1 1 [] 0 ≤
              ∑ i ∈ Finset.range (s + 1 + 1), (Nat.choose (s + 1) i : ℤ) *
                hurwitzPow (genHannaSeq 1 1 []) m i * genHannaSeq 1 1 [] (s + 1 - i) := by
            have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (s + 1 + 1) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; simp; omega
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i =>
              (Nat.choose (s + 1) i : ℤ) * hurwitzPow (genHannaSeq 1 1 []) m i *
                genHannaSeq 1 1 [] (s + 1 - i)) hsub fun i _ _ =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hnonneg m i))
                (by rw [← a386645_coe]; positivity)
            rw [Finset.sum_pair (by omega)] at hle
            simpa using hle
          rw [genHannaSeq_one, genHannaSeq_zero, Nat.choose_succ_self_right, Nat.choose_self]
            at hpair
          have h1 := ih s hsm
          have h2 := ih (s + 1) hsm'
          have hnat : (s + 1) * (Nat.factorial m / Nat.factorial (m - s)) +
              Nat.factorial m / Nat.factorial (m - (s + 1)) =
              Nat.factorial (m + 1) / Nat.factorial (m + 1 - (s + 1)) := by
            have hd1 : Nat.factorial (m - s) ∣ Nat.factorial m :=
              Nat.factorial_dvd_factorial (Nat.sub_le m s)
            have hd2 : Nat.factorial (m - (s + 1)) ∣ Nat.factorial m :=
              Nat.factorial_dvd_factorial (Nat.sub_le m (s + 1))
            have hms : m - s = (m - (s + 1)) + 1 := by omega
            have hq2 : Nat.factorial m / Nat.factorial (m - (s + 1)) =
                (m - s) * (Nat.factorial m / Nat.factorial (m - s)) := by
              refine (Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _) ?_)
              have hrw : Nat.factorial (m - s) = (m - s) * Nat.factorial (m - (s + 1)) := by
                conv_lhs => rw [hms, Nat.factorial_succ, ← hms]
              calc Nat.factorial m = Nat.factorial m / Nat.factorial (m - s) *
                    Nat.factorial (m - s) := (Nat.div_mul_cancel hd1).symm
                _ = Nat.factorial (m - (s + 1)) *
                    ((m - s) * (Nat.factorial m / Nat.factorial (m - s))) := by rw [hrw]; ring
            rw [Nat.succ_sub_succ_eq_sub, hq2]
            refine (Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _) ?_).symm
            calc Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
              _ = (m + 1) * (Nat.factorial m / Nat.factorial (m - s) * Nat.factorial (m - s)) := by
                  rw [Nat.div_mul_cancel hd1]
              _ = Nat.factorial (m - s) * ((s + 1) * (Nat.factorial m / Nat.factorial (m - s)) +
                  (m - s) * (Nat.factorial m / Nat.factorial (m - s))) := by
                  have hadd : s + 1 + (m - s) = m + 1 := by omega
                  rw [← add_mul, hadd]; ring
          have hz : ((Nat.factorial (m + 1) / Nat.factorial (m + 1 - (s + 1)) : ℕ) : ℤ) =
              ((s + 1 : ℕ) : ℤ) * ((Nat.factorial m / Nat.factorial (m - s) : ℕ) : ℤ) +
                ((Nat.factorial m / Nat.factorial (m - (s + 1)) : ℕ) : ℤ) := by
            exact_mod_cast hnat.symm
          have h1m : ((s + 1 : ℕ) : ℤ) * ((Nat.factorial m / Nat.factorial (m - s) : ℕ) : ℤ) ≤
              ((s + 1 : ℕ) : ℤ) * hurwitzPow (genHannaSeq 1 1 []) m s :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          simp only [mul_one] at hpair
          exact le_trans (by rw [hz]; exact add_le_add h1m (by simpa using h2)) hpair
        · have heq : s = m := by omega
          subst heq
          simp only [Nat.sub_self, Nat.factorial_zero, Nat.div_one, Nat.factorial_succ]
          have h1 := ih s le_rfl
          simp only [Nat.sub_self, Nat.factorial_zero, Nat.div_one] at h1
          have h1m : ((s + 1 : ℕ) : ℤ) * (Nat.factorial s : ℤ) ≤
              ((s + 1 : ℕ) : ℤ) * hurwitzPow (genHannaSeq 1 1 []) s s :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          exact le_trans (by push_cast; exact h1m) hsingle
  have hbranch_lb : ∀ k r : ℕ, r ≤ k * k →
      (Nat.factorial (k * k) / Nat.factorial (k * k - r) : ℕ) ≤
        (genHannaBranch 1 1 [] k r).toNat := by
    intro k r hr
    have hdom : ∀ m j, 0 ≤ hurwitzPow (genHannaSeq 1 1 []) m j ∧
        hurwitzPow (genHannaSeq 1 1 []) k j ≤
          hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq 1 1 []) (1 * k))
            (hurwitzSmul 1 (genHannaLog 1 1 []))) (polyHurwitz []) j := by
      intro m j
      refine ⟨?_, ?_⟩
      · induction m generalizing j with
        | zero => cases j <;> simp [hurwitzPow, hurwitzOne]
        | succ m ihm =>
          rw [hurwitzPow, hurwitzMul]
          refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ihm i))
            (by rw [← a386645_coe]; positivity)
      · simp only [hurwitzAdd, hurwitzSmul, one_mul, polyHurwitz, List.getD_nil, mul_zero,
          ite_self, add_zero, le_add_iff_nonneg_right, ← a386645Log_coe]
        positivity
    have hpow_mono : ∀ {f g : ℕ → ℤ}, (∀ j, 0 ≤ f j) → (∀ j, f j ≤ g j) →
        ∀ t j, hurwitzPow f t j ≤ hurwitzPow g t j := by
      intro f g hf hfg t
      induction t with
      | zero => intro j; exact le_rfl
      | succ t iht =>
        intro j
        rw [hurwitzPow, hurwitzMul, hurwitzPow, hurwitzMul]
        have hft_all : ∀ a b, 0 ≤ hurwitzPow f a b := fun a => by
          induction a with
          | zero => intro b; cases b <;> simp [hurwitzPow, hurwitzOne]
          | succ a iha =>
            intro b; rw [hurwitzPow, hurwitzMul]
            exact Finset.sum_nonneg fun l _ =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (iha l)) (hf _)
        refine Finset.sum_le_sum fun i _ => ?_
        have hft : 0 ≤ hurwitzPow f t i := hft_all t i
        have hgt : 0 ≤ hurwitzPow g t i := le_trans hft (iht i)
        have hc : (0 : ℤ) ≤ (Nat.choose j i : ℤ) := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (iht i) hc) (hfg _) (hf _)
          (mul_nonneg hc hgt)
    have hpow_mul : ∀ (f : ℕ → ℤ) (a b j : ℕ),
        hurwitzPow (hurwitzPow f a) b j = hurwitzPow f (a * b) j := by
      intro f a b j
      have he : intEgf (hurwitzPow (hurwitzPow f a) b) = intEgf (hurwitzPow f (a * b)) := by
        simp [intEgf_pow, pow_mul]
      exact congrFun (intEgf_inj he) j
    have hle : ((Nat.factorial (k * k) / Nat.factorial (k * k - r) : ℕ) : ℤ) ≤
        genHannaBranch 1 1 [] k r :=
      le_trans (hpow_lb (k * k) r hr) (by
        rw [← hpow_mul]
        exact hpow_mono (fun j => (hdom k j).1) (fun j => (hdom k j).2) k r)
    exact (Int.le_toNat (le_trans (Nat.cast_nonneg _) hle)).mpr hle
  refine ⟨650 * K ^ 4, fun n hn => ?_⟩
  have hK4 : 1 ≤ K ^ 4 := Nat.pow_pos hK.1
  set k := n / 3
  set r := n - k
  have hkK : 216 * K ^ 4 ≤ k := by omega
  have hk216 : 216 ≤ k := le_trans (by nlinarith) hkK
  have hrmax : r ≤ 2 * k + 2 := by omega
  have hrk : r ≤ k * k := by nlinarith
  have hff : k ^ (2 * r) ≤ 2 ^ r * (Nat.factorial (k * k) / Nat.factorial (k * k - r)) := by
    have hdvd : Nat.factorial (k * k - r) ∣ Nat.factorial (k * k) :=
      Nat.factorial_dvd_factorial (Nat.sub_le _ _)
    have hstep : ∀ t, t ≤ r → (k * k) ^ t * Nat.factorial (k * k - r) ≤
        2 ^ t * Nat.factorial (k * k - r + t) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t iht =>
        intro ht
        have hfac : k * k ≤ 2 * (k * k - r + t + 1) := by
          have h2r : 2 * r ≤ k * k := by nlinarith
          omega
        calc (k * k) ^ (t + 1) * Nat.factorial (k * k - r)
            = k * k * ((k * k) ^ t * Nat.factorial (k * k - r)) := by rw [pow_succ']; ring
          _ ≤ (2 * (k * k - r + t + 1)) * (2 ^ t * Nat.factorial (k * k - r + t)) :=
              Nat.mul_le_mul hfac (iht (by omega))
          _ = 2 ^ (t + 1) * ((k * k - r + t + 1) * Nat.factorial (k * k - r + t)) := by
              rw [pow_succ']; ring
          _ = 2 ^ (t + 1) * Nat.factorial (k * k - r + (t + 1)) := by
              rw [show k * k - r + (t + 1) = (k * k - r + t) + 1 by omega, Nat.factorial_succ]
    have hfull := hstep r le_rfl
    rw [Nat.sub_add_cancel hrk, ← Nat.div_mul_cancel hdvd, ← mul_assoc] at hfull
    have hkk : (k * k) ^ r = k ^ (2 * r) := by rw [← sq, ← pow_mul]
    rw [← hkk]
    exact Nat.le_of_mul_le_mul_right hfull (Nat.factorial_pos _)
  have han : Nat.choose n k * (Nat.factorial (k * k) / Nat.factorial (k * k - r)) ≤ a386645 n := by
    have hz : (Nat.choose n k : ℤ) * genHannaBranch 1 1 [] k r ≤ genHannaSeq 1 1 [] n := by
      rw [genHannaSeq_rec]
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      refine Finset.single_le_sum (f := fun m => (Nat.choose n m : ℤ) *
        genHannaBranch 1 1 [] m (n - m)) (fun m _ => ?_) hmem
      have hbn : 0 ≤ genHannaBranch 1 1 [] m (n - m) := by
        unfold genHannaBranch
        generalize hF : hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq 1 1 []) (1 * m))
          (hurwitzSmul 1 (genHannaLog 1 1 []))) (polyHurwitz []) = F
        have hF0 : ∀ j, 0 ≤ F j := by
          intro j; rw [← hF]
          simp only [hurwitzAdd, hurwitzSmul, one_mul, polyHurwitz, List.getD_nil, mul_zero,
            ite_self, add_zero, ← a386645Log_coe]
          refine add_nonneg ?_ (Nat.cast_nonneg _)
          clear hF
          have hapow : ∀ a b, 0 ≤ hurwitzPow (genHannaSeq 1 1 []) a b := fun a => by
            induction a with
            | zero => intro b; cases b <;> simp [hurwitzPow, hurwitzOne]
            | succ a iha =>
              intro b; rw [hurwitzPow, hurwitzMul]
              exact Finset.sum_nonneg fun l _ =>
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (iha l))
                  (by rw [← a386645_coe]; positivity)
          exact hapow m j
        clear hF
        have hFpow : ∀ a b, 0 ≤ hurwitzPow F a b := fun a => by
          induction a with
          | zero => intro b; cases b <;> simp [hurwitzPow, hurwitzOne]
          | succ a iha =>
            intro b; rw [hurwitzPow, hurwitzMul]
            exact Finset.sum_nonneg fun l _ =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (iha l)) (hF0 _)
        exact hFpow m (n - m)
      exact mul_nonneg (Nat.cast_nonneg _) hbn
    have hbr := hbranch_lb k r hrk
    rw [← a386645_coe] at hz
    have hbr' : ((Nat.factorial (k * k) / Nat.factorial (k * k - r) : ℕ) : ℤ) ≤
        genHannaBranch 1 1 [] k r := by
      by_cases hneg : genHannaBranch 1 1 [] k r < 0
      · have h0 : (genHannaBranch 1 1 [] k r).toNat = 0 := Int.toNat_of_nonpos (le_of_lt hneg)
        have hpos : 0 < Nat.factorial (k * k) / Nat.factorial (k * k - r) :=
          Nat.div_pos (Nat.factorial_le (Nat.sub_le _ _)) (Nat.factorial_pos _)
        omega
      · have := Int.ofNat_le.mpr hbr
        rwa [Int.toNat_of_nonneg (not_lt.mp hneg)] at this
    have hmul :
        ((Nat.choose n k * (Nat.factorial (k * k) / Nat.factorial (k * k - r)) : ℕ) : ℤ) ≤
          (a386645 n : ℤ) := by
      push_cast; exact le_trans (mul_le_mul_of_nonneg_left hbr' (Nat.cast_nonneg _)) hz
    exact_mod_cast hmul
  have hfac_ub : 2 ^ r * (Nat.factorial k * Nat.factorial r * K ^ n) ≤ k ^ (2 * r) := by
    have hr3k : r ≤ 3 * k := by omega
    have hn4k : n ≤ 4 * k := by omega
    have hk1 : 1 ≤ k := by omega
    calc 2 ^ r * (Nat.factorial k * Nat.factorial r * K ^ n)
        ≤ 2 ^ r * (k ^ k * r ^ r * K ^ n) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.factorial_le_pow k)
              (Nat.factorial_le_pow r)))
      _ ≤ 2 ^ r * (k ^ k * (3 * k) ^ r * K ^ n) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr3k r)))
      _ = k ^ (k + r) * (6 ^ r * K ^ n) := by
          rw [pow_add, Nat.mul_pow 3 k r, show (6 : ℕ) = 2 * 3 by norm_num, Nat.mul_pow 2 3 r]
          ring
      _ ≤ k ^ (k + r) * (6 ^ (3 * k) * K ^ (4 * k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hr3k)
            (Nat.pow_le_pow_right hK.1 hn4k))
      _ = k ^ (k + r) * (216 * K ^ 4) ^ k := by
          rw [pow_mul 6 3 k, pow_mul K 4 k, ← Nat.mul_pow]; norm_num
      _ ≤ k ^ (k + r) * k ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkK k)
      _ ≤ k ^ (k + r) * k ^ (r - k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk1 (by omega))
      _ = k ^ (2 * r) := by rw [← pow_add]; congr 1; omega
  have hnat_final : Nat.factorial n * K ^ n ≤ a386645 n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := r) (by omega))
    have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    calc 2 ^ r * (Nat.factorial n * K ^ n)
        = Nat.choose n k * (2 ^ r * (Nat.factorial k * Nat.factorial r * K ^ n)) := by
            rw [← hch]; ring
      _ ≤ Nat.choose n k * k ^ (2 * r) := Nat.mul_le_mul_left _ hfac_ub
      _ ≤ Nat.choose n k * (2 ^ r * (Nat.factorial (k * k) / Nat.factorial (k * k - r))) :=
            Nat.mul_le_mul_left _ hff
      _ = 2 ^ r * (Nat.choose n k * (Nat.factorial (k * k) / Nat.factorial (k * k - r))) := by
            ring
      _ ≤ 2 ^ r * a386645 n := Nat.mul_le_mul_left _ han
  have hq_final : (K : ℚ) ^ n ≤ (a386645 n : ℚ) / (Nat.factorial n : ℚ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), mul_comm]
    exact_mod_cast hnat_final
  refine le_trans (le_abs_self (R ^ n)) ?_
  rw [abs_pow]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg R) hK.2 n) hq_final

/-! ### Section 2. Hurwitz Frobenius Lifting and Universal Self-Modulus Gauss Congruences -/

private theorem factorial_dvd_hurwitzPow (h : ℕ → ℤ) (hh : h 0 = 0) :
    ∀ r n : ℕ, (Nat.factorial r : ℤ) ∣ hurwitzPow h r n := by
  intro r
  induction r with
  | zero => intro n; simp
  | succ r ih =>
    intro n
    cases n with
    | zero => simp [hurwitzPow_zero_at, hh]
    | succ m =>
      change (Nat.factorial (r + 1) : ℤ) ∣ hurwitzDeriv (hurwitzPow h (r + 1)) m
      rw [hurwitzDeriv_pow, Nat.factorial_succ, Nat.cast_mul]
      refine mul_dvd_mul_left ((r + 1 : ℕ) : ℤ) ?_
      refine Finset.dvd_sum fun k _ => ?_
      exact dvd_mul_of_dvd_right (ih (m - k)) _

private theorem hurwitzPow_add_one (h : ℕ → ℤ) (m n : ℕ) :
    hurwitzPow (hurwitzAdd hurwitzOne h) m n =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) * hurwitzPow h j n := by
  have he : intEgf (hurwitzPow (hurwitzAdd hurwitzOne h) m) =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.C (Nat.choose m j : ℚ) * intEgf (hurwitzPow h j) := by
    rw [intEgf_pow, intEgf_add, intEgf_one, add_comm 1 (intEgf h), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, intEgf_pow, map_natCast, mul_comm]
  have hc := congrArg (PowerSeries.coeff n) he
  simp only [coeff_intEgf, map_sum, PowerSeries.coeff_C_mul, ← mul_div_assoc,
    ← sum_div_rat] at hc
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq := (div_left_inj' hfn).mp hc
  exact_mod_cast hq

/-- Hurwitz divided-power Frobenius lifting: for every Hurwitz series `f : Nat -> Int` with `f(0) =
1`,
every prime `p`, every exponent `e : Nat`, and every `n : Nat`,
`(f^(p^e))(n) = hurwitzOne(n) (mod p^e)`, and for `e >= 1`,
`(hurwitzInv f)(n) = (f^(p^e - 1))(n) (mod p^e)`. -/
private theorem prime_dvd_choose {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hlt : k < p) :
    p ∣ Nat.choose p k := by
  have hid := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
  rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hk] at hid
  refine (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)).dvd_of_dvd_mul_left ?_
  exact ⟨Nat.choose (p - 1) (k - 1), by linarith⟩

theorem hurwitzPow_prime_pow_cong_one (f : ℕ → ℤ) (hf : f 0 = 1) {p : ℕ} (hp : Nat.Prime p) :
    (∀ e n : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (hurwitzPow f (p ^ e) n - hurwitzOne n)) ∧
      (∀ e n : ℕ, 1 ≤ e → ((p ^ e : ℕ) : ℤ) ∣ (hurwitzInv f n - hurwitzPow f (p ^ e - 1) n)) := by
  have hpow_mul : ∀ (g : ℕ → ℤ) (a b n : ℕ),
      hurwitzPow (hurwitzPow g a) b n = hurwitzPow g (a * b) n := by
    intro g a b n
    have he : intEgf (hurwitzPow (hurwitzPow g a) b) = intEgf (hurwitzPow g (a * b)) := by
      simp [intEgf_pow, pow_mul]
    exact congrFun (intEgf_inj he) n
  have h1 : ∀ n : ℕ, (p : ℤ) ∣ (hurwitzPow f p n - hurwitzOne n) := by
    intro n
    set h : ℕ → ℤ := fun j => f j - hurwitzOne j
    have hh0 : h 0 = 0 := by simp [h, hf, hurwitzOne]
    have hfeq : f = hurwitzAdd hurwitzOne h := by funext j; simp [hurwitzAdd, h]
    obtain ⟨pm1, hpm1⟩ : ∃ pm1, p = pm1 + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have hsplit_sum : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.range (p + 1), G k =
        ∑ k ∈ Finset.range (p - 1), G (k + 1) + G 0 + G p := fun G => by
      rw [Finset.sum_range_succ]
      conv_lhs => arg 1; rw [hpm1]
      rw [Finset.sum_range_succ', show pm1 = p - 1 by omega]
    rw [hfeq, hurwitzPow_add_one, hsplit_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, hurwitzPow, Nat.choose_self]
    have hsub : (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n +
        hurwitzOne n + hurwitzPow f 0 n * 0) = 0 → True := fun _ => trivial
    clear hsub
    have hsplit :
        (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) *
            hurwitzPow h (k + 1) n + hurwitzOne n) +
          hurwitzMul (hurwitzPow h (p - 1)) h n - hurwitzOne n =
        (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n) +
          hurwitzPow h p n := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      have hpp : hurwitzPow h p n = hurwitzMul (hurwitzPow h (p - 1)) h n := by
        rw [← hp1]; rfl
      rw [hpp]; ring
    have hrw : Finset.range p = Finset.range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
    have hgoal : (p : ℤ) ∣
        (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n) +
          hurwitzPow h p n := by
      refine dvd_add (Finset.dvd_sum fun k hk => ?_) ?_
      · have hlt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
        have hdvd : p ∣ Nat.choose p (k + 1) := prime_dvd_choose hp (Nat.succ_pos k) hlt
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvd) _
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos le_rfl))
          (factorial_dvd_hurwitzPow h hh0 p n)
    have hmatch :
        (∑ x ∈ Finset.range p, (Nat.choose p x : ℤ) * hurwitzPow h x n) + hurwitzPow h p n -
          hurwitzOne n =
        (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n) +
          hurwitzPow h p n := by
      rw [hrw, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, hurwitzPow]
      ring
    have hring : (∑ k ∈ Finset.range (p - 1),
          (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n) +
          hurwitzOne n + hurwitzPow h p n - hurwitzOne n =
        (∑ k ∈ Finset.range (p - 1),
          (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n) + hurwitzPow h p n := by ring
    change (p : ℤ) ∣
      ((∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) * hurwitzPow h (k + 1) n) +
        hurwitzOne n + hurwitzPow h p n - hurwitzOne n)
    rwa [hring]
  have hmain : ∀ e n : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (hurwitzPow f (p ^ e) n - hurwitzOne n) := by
    intro e
    induction e with
    | zero => intro n; simp
    | succ e ih =>
      cases e with
      | zero => simpa using h1
      | succ d =>
        intro n
        set pe := p ^ (d + 1)
        have hpe_pos : 0 < (pe : ℤ) := Nat.cast_pos.mpr (Nat.pow_pos hp.pos)
        set g : ℕ → ℤ := fun j => (hurwitzPow f pe j - hurwitzOne j) / (pe : ℤ)
        have hgeq : hurwitzPow f pe = hurwitzAdd hurwitzOne (hurwitzSmul (pe : ℤ) g) := by
          funext j
          simp only [hurwitzAdd, hurwitzSmul, g]
          rw [Int.mul_ediv_cancel' (ih j)]; ring
        have hsmul_pow : ∀ (c : ℤ) (q : ℕ → ℤ) (k m : ℕ),
            hurwitzPow (hurwitzSmul c q) k m = c ^ k * hurwitzPow q k m := by
          intro c q k
          induction k with
          | zero => intro m; simp [hurwitzPow]
          | succ k ihk =>
            intro m
            simp only [hurwitzPow, hurwitzMul, hurwitzSmul, ihk, pow_succ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [pow_succ (a := p) (d + 1), ← hpow_mul, hgeq, hurwitzPow_add_one]
        have hrw : Finset.range (p + 1) = Finset.range (p - 1 + 1 + 1) := by
          rw [Nat.sub_add_cancel hp.pos]
        rw [hrw, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_add_cancel hp.pos,
          Nat.choose_self, hurwitzPow]
        have hcancel :
            (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) *
                ((pe : ℤ) ^ (k + 1) * hurwitzPow g (k + 1) n) + hurwitzOne n) +
              (pe : ℤ) ^ p * hurwitzMul (hurwitzPow g (p - 1)) g n - hurwitzOne n =
            (∑ k ∈ Finset.range (p - 1), (Nat.choose p (k + 1) : ℤ) *
                (pe : ℤ) ^ (k + 1) * hurwitzPow g (k + 1) n) +
              (pe : ℤ) ^ p * hurwitzMul (hurwitzPow g (p - 1)) g n := by
          simp only [mul_assoc]; ring
        have hfold : ∀ j, hurwitzMul (hurwitzPow (hurwitzSmul (pe : ℤ) g) j)
            (hurwitzSmul (pe : ℤ) g) n = (pe : ℤ) ^ (j + 1) * hurwitzPow g (j + 1) n :=
          fun j => hsmul_pow (pe : ℤ) g (j + 1) n
        simp only [hfold]
        rw [show (p - 1) + 1 = p from by have := hp.pos; omega,
          show hurwitzPow g p n = hurwitzMul (hurwitzPow g (p - 1)) g n from by
            conv_lhs => rw [show p = (p - 1) + 1 from by have := hp.pos; omega, hurwitzPow]]
        rw [hcancel]
        have htarget : ((p ^ (d + 1) * p : ℕ) : ℤ) = (p : ℤ) * (pe : ℤ) := by
          simp [pe, mul_comm]
        rw [htarget]
        refine dvd_add (Finset.dvd_sum fun k hk => ?_) ?_
        · have hlt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
          have hdvd : (p : ℤ) ∣ (Nat.choose p (k + 1) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp (Nat.succ_pos k) hlt)
          have hped : (pe : ℤ) ∣ (pe : ℤ) ^ (k + 1) := dvd_pow_self _ (Nat.succ_ne_zero k)
          exact dvd_mul_of_dvd_left (mul_dvd_mul hdvd hped) _
        · refine dvd_mul_of_dvd_left ?_ _
          have h2 : d + 2 ≤ (d + 1) * p := by
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          have : ((p ^ (d + 2) : ℕ) : ℤ) ∣ ((p ^ ((d + 1) * p) : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p h2)
          have hrew1 : ((p ^ (d + 2) : ℕ) : ℤ) = (p : ℤ) * (pe : ℤ) := by
            simp [pe, pow_succ, mul_comm]
          have hrew2 : ((p ^ ((d + 1) * p) : ℕ) : ℤ) = (pe : ℤ) ^ p := by
            simp [pe, pow_mul]
          rwa [hrew1, hrew2] at this
  refine ⟨hmain, fun e n he => ?_⟩
  have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hsub : p ^ e - 1 + 1 = p ^ e := Nat.sub_add_cancel hpe1
  have hprod : hurwitzMul (hurwitzPow f (p ^ e - 1)) f = hurwitzPow f (p ^ e) := by
    rw [← hsub]; rfl
  have hid : hurwitzInv f n - hurwitzPow f (p ^ e - 1) n =
      -hurwitzMul (fun j => hurwitzPow f (p ^ e) j - hurwitzOne j) (hurwitzInv f) n := by
    have heq : hurwitzMul (fun j => hurwitzPow f (p ^ e) j - hurwitzOne j) (hurwitzInv f) n =
        hurwitzMul (hurwitzPow f (p ^ e)) (hurwitzInv f) n - hurwitzInv f n := by
      have h1 : ∑ x ∈ Finset.range (n + 1),
          (Nat.choose n x : ℤ) * hurwitzOne x * hurwitzInv f (n - x) = hurwitzInv f n :=
        hurwitzOne_mul (hurwitzInv f) n
      simp only [hurwitzMul, mul_sub, sub_mul, Finset.sum_sub_distrib, h1]
    rw [heq, ← hprod, hurwitzMul_assoc]
    have hfi : hurwitzMul (hurwitzPow f (p ^ e - 1)) (hurwitzMul f (hurwitzInv f)) n =
        hurwitzPow f (p ^ e - 1) n := by
      rw [hurwitzMul_congr (fun _ _ => rfl) (fun j _ => hurwitzMul_inv f hf j), hurwitzMul_one]
    rw [hfi]; ring
  rw [hid, dvd_neg]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hmain e k) _) _

private theorem hurwitzMul_modEq {M : ℤ} {f₁ f₂ g₁ g₂ : ℕ → ℤ} {n : ℕ}
    (hf : ∀ j ≤ n, M ∣ (f₁ j - f₂ j)) (hg : ∀ j ≤ n, M ∣ (g₁ j - g₂ j)) :
    M ∣ (hurwitzMul f₁ g₁ n - hurwitzMul f₂ g₂ n) := by
  simp only [hurwitzMul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk => ?_
  have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrew : (Nat.choose n k : ℤ) * f₁ k * g₁ (n - k) -
      (Nat.choose n k : ℤ) * f₂ k * g₂ (n - k) =
      (Nat.choose n k : ℤ) * ((f₁ k - f₂ k) * g₁ (n - k) + f₂ k * (g₁ (n - k) - g₂ (n - k))) := by
    ring
  rw [hrew]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (hf k hkl) _)
    (dvd_mul_of_dvd_right (hg (n - k) (Nat.sub_le n k)) _)) _

private theorem hurwitzPow_modEq {M : ℤ} {f₁ f₂ : ℕ → ℤ} {n : ℕ}
    (hf : ∀ j ≤ n, M ∣ (f₁ j - f₂ j)) (k : ℕ) :
    ∀ m ≤ n, M ∣ (hurwitzPow f₁ k m - hurwitzPow f₂ k m) := by
  induction k with
  | zero => intro m _; simp [hurwitzPow]
  | succ k ih =>
    intro m hm
    exact hurwitzMul_modEq (fun j hj => ih j (le_trans hj hm)) (fun j hj => hf j (le_trans hj hm))

private theorem hurwitzPow_period_exp (f : ℕ → ℤ) (hf : f 0 = 1) {p : ℕ} (hp : Nat.Prime p)
    (e m q n : ℕ) :
    ((p ^ e : ℕ) : ℤ) ∣ (hurwitzPow f (m + q * p ^ e) n - hurwitzPow f m n) := by
  have hadd : ∀ a b j, hurwitzPow f (a + b) j =
      hurwitzMul (hurwitzPow f a) (hurwitzPow f b) j := by
    intro a b j
    have he : intEgf (hurwitzPow f (a + b)) =
        intEgf (hurwitzMul (hurwitzPow f a) (hurwitzPow f b)) := by
      simp [intEgf_pow, intEgf_mul, pow_add]
    exact congrFun (intEgf_inj he) j
  have hmul : ∀ a b j, hurwitzPow f (a * b) j = hurwitzPow (hurwitzPow f b) a j := by
    intro a b j
    have he : intEgf (hurwitzPow f (a * b)) = intEgf (hurwitzPow (hurwitzPow f b) a) := by
      simp [intEgf_pow, ← pow_mul, mul_comm]
    exact congrFun (intEgf_inj he) j
  rw [hadd, ← hurwitzMul_one (hurwitzPow f m) n]
  refine hurwitzMul_modEq (fun _ _ => by simp) fun j _ => ?_
  rw [hmul]
  have h1 := hurwitzPow_modEq (n := j)
    (fun i _ => (hurwitzPow_prime_pow_cong_one f hf hp).1 e i) q j le_rfl
  have hone : ∀ k i, hurwitzPow hurwitzOne k i = hurwitzOne i := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk => intro i; rw [hurwitzPow, hurwitzMul_one]; exact ihk i
  rwa [hone q j] at h1

private theorem genHannaBranch_period_index (c : ℕ) (u : ℤ) (P : List ℤ) {p : ℕ}
    (hp : Nat.Prime p) (e m q n : ℕ) :
    ((p ^ e : ℕ) : ℤ) ∣
      (genHannaBranch c u P (m + q * p ^ e) n - genHannaBranch c u P m n) := by
  unfold genHannaBranch
  set F₁ := hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq c u P) (c * (m + q * p ^ e)))
    (hurwitzSmul u (genHannaLog c u P))) (polyHurwitz P)
  set F₂ := hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq c u P) (c * m))
    (hurwitzSmul u (genHannaLog c u P))) (polyHurwitz P)
  have hF : ∀ j ≤ n, ((p ^ e : ℕ) : ℤ) ∣ (F₁ j - F₂ j) := by
    intro j _
    have hdiff : F₁ j - F₂ j = hurwitzPow (genHannaSeq c u P) (c * m + c * q * p ^ e) j -
        hurwitzPow (genHannaSeq c u P) (c * m) j := by
      simp only [F₁, F₂, hurwitzAdd]
      have : c * (m + q * p ^ e) = c * m + c * q * p ^ e := by ring
      rw [this]; ring
    rw [hdiff]
    exact hurwitzPow_period_exp _ (genHannaSeq_zero c u P) hp e (c * m) (c * q) j
  have hF₂0 : F₂ 0 = 1 := by
    simp [F₂, hurwitzAdd, hurwitzSmul, hurwitzPow_zero_at, genHannaSeq_zero, genHannaLog,
      hurwitzLog, polyHurwitz]
  have hstep1 := hurwitzPow_modEq hF (m + q * p ^ e) n le_rfl
  have hstep2 := hurwitzPow_period_exp F₂ hF₂0 hp e m q n
  have hsum := dvd_add hstep1 hstep2
  simpa using hsum

/-- Finite `p^e`-branch Frobenius reduction: modulo every prime power `p^e`, the generalized Hanna
sequence collapses to `p^e` residue branches indexed by `r = k mod p^e`. -/
theorem genHanna_finite_branch_reduction (c : ℕ) (u : ℤ) (P : List ℤ) {p : ℕ} (hp : Nat.Prime p)
    (e m : ℕ) :
    ((p ^ e : ℕ) : ℤ) ∣
      (genHannaSeq c u P m -
        ∑ r ∈ Finset.range (p ^ e),
          ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % p ^ e = r),
            (Nat.choose m k : ℤ) *
              hurwitzPow (hurwitzAdd (hurwitzAdd (hurwitzPow (genHannaSeq c u P) (c * r))
                (hurwitzSmul u (genHannaLog c u P))) (polyHurwitz P)) r (m - k)) := by
  have hpe : 0 < p ^ e := Nat.pow_pos hp.pos
  have hpart :
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * genHannaBranch c u P k (m - k) =
      ∑ r ∈ Finset.range (p ^ e),
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % p ^ e = r),
          (Nat.choose m k : ℤ) * genHannaBranch c u P k (m - k) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hk => ⟨k % p ^ e, Nat.mod_lt k hpe, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun k h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [genHannaSeq_rec, hpart, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk => ?_
  have hkr : k % p ^ e = r := (Finset.mem_filter.mp hk).2
  have hkdiv : k = r + k / p ^ e * p ^ e := by
    have := Nat.mod_add_div k (p ^ e); rw [hkr, mul_comm (p ^ e)] at this; exact this.symm
  change ((p ^ e : ℕ) : ℤ) ∣
    ((Nat.choose m k : ℤ) * genHannaBranch c u P k (m - k) -
      (Nat.choose m k : ℤ) * genHannaBranch c u P r (m - k))
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  rw [show genHannaBranch c u P k (m - k) =
    genHannaBranch c u P (r + k / p ^ e * p ^ e) (m - k) from by rw [← hkdiv]]
  exact genHannaBranch_period_index c u P hp e r (k / p ^ e) (m - k)

private theorem nat_dvd_of_prime_pow_dvd {n : ℕ} (hn : 1 ≤ n) {z : ℤ}
    (h : ∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n → ((p ^ e : ℕ) : ℤ) ∣ z) : (n : ℤ) ∣ z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · set p := Nat.minFac n
      have hp : Nat.Prime p := Nat.minFac_prime h1
      have hfactor : ∀ m : ℕ, 1 ≤ m → ∃ e q : ℕ, m = p ^ e * q ∧ ¬ p ∣ q := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm
          by_cases hpm : p ∣ m
          · rcases hpm with ⟨m', rfl⟩
            have hm'1 : 1 ≤ m' := by
              rcases m' with _ | m'; · simp at hm
              · omega
            have hm'lt : m' < p * m' := by
              have := hp.two_le; nlinarith
            obtain ⟨e, q, hmq, hnq⟩ := ihm m' hm'lt hm'1
            exact ⟨e + 1, q, by rw [hmq, pow_succ]; ring, hnq⟩
          · exact ⟨0, m, by simp, hpm⟩
      obtain ⟨e, q, hnq, hnpq⟩ := hfactor n hn
      have he1 : 1 ≤ e := by
        rcases e with _ | e
        · rw [pow_zero, one_mul] at hnq; subst hnq; exact absurd (Nat.minFac_dvd n) hnpq
        · omega
      have hq1 : 1 ≤ q := by
        rcases q with _ | q; · simp [hnq] at hn
        · omega
      have hpe_gt : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
      have hqlt : q < n := by rw [hnq]; nlinarith
      have hd1 : ((p ^ e : ℕ) : ℤ) ∣ z := h p e hp ⟨q, hnq⟩
      have hd2 : (q : ℤ) ∣ z := ih q hqlt hq1 fun p' e' hp' hd =>
        h p' e' hp' (dvd_trans hd ⟨p ^ e, by rw [hnq, mul_comm]⟩)
      have hcop : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr hnpq).pow_left e
      rw [hnq, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hd1 hd2

private theorem prime_pow_dvd_choose_term {p e n k : ℕ} (hp : Nat.Prime p) (hdn : p ^ e ∣ n)
    (hk1 : 1 ≤ k) (hkn : k < n) {b : ℤ}
    (hb : ∀ d : ℕ, p ^ d ∣ k → ((p ^ d : ℕ) : ℤ) ∣ b) :
    ((p ^ e : ℕ) : ℤ) ∣ (Nat.choose n k : ℤ) * b := by
  have hfactor : ∀ m : ℕ, 1 ≤ m → ∃ d q : ℕ, m = p ^ d * q ∧ ¬ p ∣ q := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro hm
      by_cases hpm : p ∣ m
      · rcases hpm with ⟨m', rfl⟩
        have hm'1 : 1 ≤ m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | hpos
          · simp at hm
          · exact hpos
        have hm'lt : m' < p * m' := by have := hp.two_le; nlinarith
        obtain ⟨d, q, hmq, hnq⟩ := ihm m' hm'lt hm'1
        exact ⟨d + 1, q, by rw [hmq, pow_succ]; ring, hnq⟩
      · exact ⟨0, m, by simp, hpm⟩
  obtain ⟨d, q, hkq, hnpq⟩ := hfactor k hk1
  by_cases hde : e ≤ d
  · exact dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hde))
      (hb d ⟨q, hkq⟩)) _
  · have hlt : d < e := not_le.mp hde
    have hid : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1' : k - 1 + 1 = k := by omega
      rw [hn1, hk1'] at this
      linarith
    rcases hdn with ⟨t, rfl⟩
    have hsplit : p ^ e = p ^ d * p ^ (e - d) := by rw [← pow_add]; congr 1; omega
    have hcanc : q * Nat.choose (p ^ e * t) k =
        p ^ (e - d) * (t * Nat.choose (p ^ e * t - 1) (k - 1)) := by
      have hpos : 0 < p ^ d := Nat.pow_pos hp.pos
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc p ^ d * (q * Nat.choose (p ^ e * t) k)
          = k * Nat.choose (p ^ e * t) k := by rw [hkq]; ring
        _ = p ^ e * t * Nat.choose (p ^ e * t - 1) (k - 1) := hid
        _ = p ^ d * (p ^ (e - d) * (t * Nat.choose (p ^ e * t - 1) (k - 1))) := by
            rw [hsplit]; ring
    have hcop : Nat.Coprime (p ^ (e - d)) q := (hp.coprime_iff_not_dvd.mpr hnpq).pow_left _
    have hdch : p ^ (e - d) ∣ Nat.choose (p ^ e * t) k :=
      hcop.dvd_of_dvd_mul_left ⟨t * Nat.choose (p ^ e * t - 1) (k - 1), by linarith [hcanc]⟩
    rw [hsplit] at hdch ⊢
    rw [Nat.cast_mul, mul_comm ((p ^ d : ℕ) : ℤ)]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hdch) (hb d ⟨q, hkq⟩)

/-- Universal Hurwitz Gauss logarithm congruence: if `f : Nat -> Int` has `f(0) = 1`, `f(1) = 1`,
and
`f(n) = 1 (mod n)` for all `n >= 1`, then `n | (hurwitzLog f)(n)` for all `n >= 1`. -/
theorem hurwitzLog_dvd_of_cong_one (f : ℕ → ℤ) (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hcong : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ (f n - 1)) :
    ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ hurwitzLog f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn2 : 2 ≤ n := by omega
      set c : ℕ → ℤ := fun j => if j + 1 < n then hurwitzLog f (j + 1) / ((j + 1 : ℕ) : ℤ) else 0
      have hc0 : c 0 = 1 := by
        have hlt : 1 < n := by omega
        have hl1 : hurwitzLog f 1 = 1 := by
          rw [hurwitzLog_mul_self f hf0 0, hf1]; simp
        simp [c, hlt, hl1]
      set xMulC : ℕ → ℤ := fun m => if m = 0 then 0 else (m : ℤ) * c (m - 1)
      have hxC_eq : ∀ m < n, hurwitzLog f m = xMulC m := by
        intro m hm
        cases m with
        | zero => simp [hurwitzLog, xMulC]
        | succ j =>
          simp only [xMulC, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, c, hm]
          exact (Int.mul_ediv_cancel' (ih (j + 1) hm (by omega))).symm
      have hxC_egf : intEgf xMulC = PowerSeries.X * intEgf c := by
        ext m
        cases m with
        | zero => simp [coeff_intEgf, xMulC]
        | succ j =>
          rw [coeff_intEgf, mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, coeff_intEgf]
          simp only [xMulC, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
          have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          push_cast; field_simp
      have hxC_pow : ∀ k m : ℕ, k ≤ m →
          hurwitzPow xMulC k m =
            (Nat.factorial k : ℤ) * (Nat.choose m k : ℤ) * hurwitzPow c k (m - k) := by
        intro k m hkm
        have he : PowerSeries.coeff m (intEgf (hurwitzPow xMulC k)) =
            PowerSeries.coeff m (intEgf (hurwitzPow c k) * PowerSeries.X ^ k) := by
          rw [intEgf_pow, intEgf_pow, hxC_egf, mul_pow, mul_comm]
        rw [coeff_intEgf, PowerSeries.coeff_mul_X_pow', if_pos hkm, coeff_intEgf] at he
        have hch : (Nat.choose m k : ℚ) * (Nat.factorial k : ℚ) *
            (Nat.factorial (m - k) : ℚ) = (Nat.factorial m : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        have hfm : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hfmk : (Nat.factorial (m - k) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
        have hq : (hurwitzPow xMulC k m : ℚ) =
            (Nat.factorial k : ℚ) * (Nat.choose m k : ℚ) * (hurwitzPow c k (m - k) : ℚ) := by
          have h1 : (hurwitzPow xMulC k m : ℚ) =
              (hurwitzPow c k (m - k) : ℚ) * (Nat.factorial m : ℚ) /
                (Nat.factorial (m - k) : ℚ) := by
            rw [div_eq_iff hfm] at he; rw [he]; ring
          rw [h1, ← hch]; field_simp
        exact_mod_cast hq
      have hpow_eq : ∀ k : ℕ, 2 ≤ k → hurwitzPow (hurwitzLog f) k n = hurwitzPow xMulC k n := by
        intro k hk
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
        have h0pow : ∀ (g : ℕ → ℤ), g 0 = 0 → ∀ r : ℕ, hurwitzPow g (r + 1) 0 = 0 := by
          intro g hg r; simp [hurwitzPow_zero_at, hg]
        change hurwitzMul (hurwitzPow _ (t + 1)) _ n = hurwitzMul (hurwitzPow _ (t + 1)) _ n
        unfold hurwitzMul
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjl : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hj0 : j = 0
        · subst hj0
          rw [h0pow (hurwitzLog f) rfl t, h0pow xMulC rfl t]; simp
        · by_cases hjn : j = n
          · subst hjn
            simp [hurwitzLog, xMulC]
          · rw [hurwitzPow_congr (fun i hi => hxC_eq i (by omega)) (t + 1) j le_rfl,
              hxC_eq (n - j) (by omega)]
      have hexp_id : f n = hurwitzLog f n + 1 +
          ∑ k ∈ Finset.Icc 2 (n - 1), (Nat.choose n k : ℤ) * hurwitzPow c k (n - k) := by
        have he := congrArg (PowerSeries.coeff n) (intEgf_exp_log f hf0).symm
        set L := intEgf (hurwitzLog f)
        have hhs : PowerSeries.HasSubst L :=
          PowerSeries.HasSubst.of_constantCoeff_zero'
            (by simp [L, constantCoeff_intEgf, hurwitzLog])
        rw [coeff_intEgf, PowerSeries.coeff_subst' hhs,
          finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))] at he
        · have hterm : ∀ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (PowerSeries.exp ℚ) • PowerSeries.coeff n (L ^ k) =
                (hurwitzPow (hurwitzLog f) k n : ℚ) /
                  ((Nat.factorial k : ℚ) * (Nat.factorial n : ℚ)) := by
            intro k _
            rw [PowerSeries.coeff_exp, ← intEgf_pow, coeff_intEgf, smul_eq_mul,
              Algebra.algebraMap_self, RingHom.id_apply, div_mul_div_comm, one_mul]
          rw [Finset.sum_congr rfl hterm] at he
          have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hmul : (f n : ℚ) = ∑ k ∈ Finset.range (n + 1),
              (hurwitzPow (hurwitzLog f) k n : ℚ) / (Nat.factorial k : ℚ) := by
            calc (f n : ℚ) = (f n : ℚ) / (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ) := by
                  field_simp
              _ = _ := by
                  rw [he, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hfk : (Nat.factorial k : ℚ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
                  field_simp
          have hdecomp : Finset.range (n + 1) =
              insert 0 (insert 1 (insert n (Finset.Icc 2 (n - 1)))) := by
            ext k
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hdecomp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega)] at hmul
          have hk0 : (hurwitzPow (hurwitzLog f) 0 n : ℚ) / (Nat.factorial 0 : ℚ) = 0 := by
            obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
            simp [hurwitzPow, hurwitzOne]
          have hk1 : (hurwitzPow (hurwitzLog f) 1 n : ℚ) / (Nat.factorial 1 : ℚ) =
              (hurwitzLog f n : ℚ) := by
            simp [hurwitzPow, hurwitzOne_mul]
          have hkn : (hurwitzPow (hurwitzLog f) n n : ℚ) / (Nat.factorial n : ℚ) = 1 := by
            rw [hpow_eq n hn2, hxC_pow n n le_rfl, Nat.choose_self, Nat.sub_self,
              hurwitzPow_zero_at, hc0, one_pow]
            push_cast; field_simp
          have hmid : ∑ k ∈ Finset.Icc 2 (n - 1),
              (hurwitzPow (hurwitzLog f) k n : ℚ) / (Nat.factorial k : ℚ) =
              ∑ k ∈ Finset.Icc 2 (n - 1),
                ((Nat.choose n k : ℤ) * hurwitzPow c k (n - k) : ℚ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_Icc.mp hk
            have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            rw [hpow_eq k hk'.1, hxC_pow k n (by omega)]
            push_cast; field_simp
          rw [hk0, hk1, hkn, hmid] at hmul
          have hq : (f n : ℚ) = ((hurwitzLog f n + 1 +
              ∑ k ∈ Finset.Icc 2 (n - 1),
                (Nat.choose n k : ℤ) * hurwitzPow c k (n - k) : ℤ) : ℚ) := by
            push_cast at hmul ⊢; linarith
          exact_mod_cast hq
        · intro k hk
          rw [Finset.coe_range, Set.mem_Iio]
          by_contra hge
          have hgt : n < k := by omega
          have hvan : ∀ r m : ℕ, m < r → PowerSeries.coeff m (L ^ r) = 0 := by
            intro r
            induction r with
            | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
            | succ r ihr =>
              intro m hm
              rw [pow_succ, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hs : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
              by_cases hp2 : p.2 = 0
              · have : PowerSeries.coeff p.2 L = 0 := by
                  simp [hp2, L, coeff_intEgf, hurwitzLog]
                simp [this]
              · simp [ihr p.1 (by omega)]
          exact absurd (by simp [hvan k n hgt]) (Function.mem_support.mp hk)
      have hmid_dvd : (n : ℤ) ∣
          ∑ k ∈ Finset.Icc 2 (n - 1), (Nat.choose n k : ℤ) * hurwitzPow c k (n - k) := by
        refine nat_dvd_of_prime_pow_dvd hn fun p e hp hdn => Finset.dvd_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        refine prime_pow_dvd_choose_term hp hdn (by omega) (by omega) fun d hdk => ?_
        rcases hdk with ⟨q, hkq⟩
        have hper := hurwitzPow_period_exp c hc0 hp d 0 q (n - k)
        rw [zero_add, mul_comm q] at hper
        have hone : hurwitzPow c 0 (n - k) = 0 := by
          obtain ⟨t, ht⟩ : ∃ t, n - k = t + 1 := ⟨n - k - 1, by omega⟩
          simp [ht, hurwitzPow, hurwitzOne]
        rw [← hkq, hone, sub_zero] at hper
        exact hper
      have hdiff : hurwitzLog f n = (f n - 1) -
          ∑ k ∈ Finset.Icc 2 (n - 1), (Nat.choose n k : ℤ) * hurwitzPow c k (n - k) := by
        linarith
      rw [hdiff]
      exact dvd_sub (hcong n hn) hmid_dvd

/-- Universal self-modulus Gauss congruences for the entire generalized Hanna family: for every
`c : Nat`, `u : Int`, `P : List Int`, and `n >= 1`, `a(n) = 1 (mod n)` and `n | l(n)`. -/
theorem genHanna_self_modulus_congruences (c : ℕ) (u : ℤ) (P : List ℤ) :
    (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ (genHannaSeq c u P n - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ genHannaLog c u P n) := by
  have ha : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ (genHannaSeq c u P n - 1) := by
    intro n hn
    rw [genHannaSeq_rec, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      genHannaBranch_zero, Nat.cast_one, one_mul, add_sub_cancel_right]
    refine nat_dvd_of_prime_pow_dvd hn fun p e hp hdn => Finset.dvd_sum fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    cases k with
    | zero =>
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      simp [genHannaBranch, hurwitzPow, hurwitzOne]
    | succ r =>
      refine prime_pow_dvd_choose_term hp hdn (Nat.succ_pos r) hkn fun d hdk => ?_
      rcases hdk with ⟨q, hkq⟩
      have hper := genHannaBranch_period_index c u P hp d 0 q (n - (r + 1))
      rw [zero_add, mul_comm q, ← hkq] at hper
      have hone : genHannaBranch c u P 0 (n - (r + 1)) = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, n - (r + 1) = t + 1 := ⟨n - (r + 1) - 1, by omega⟩
        simp [ht, genHannaBranch, hurwitzPow, hurwitzOne]
      rwa [hone, sub_zero] at hper
  exact ⟨ha, hurwitzLog_dvd_of_cong_one _ (genHannaSeq_zero c u P) (genHannaSeq_one c u P) ha⟩

/-! ### Section 3. Graded `p`-adic Binomial Hopf Coideal and Universal Periodicity -/

private abbrev BivPoly := List (ℤ × ℕ × ℕ)

private def bivEval (Q : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ :=
  (Q.map fun t => t.1 * F (x + t.2.1) (y + t.2.2)).sum

private def bivDegLe (Q : BivPoly) (D : ℕ) : Prop :=
  ∀ t ∈ Q, t.2.1 + t.2.2 ≤ D

private def bivScale (c : ℤ) (Q : BivPoly) : BivPoly :=
  Q.map fun t => (c * t.1, t.2.1, t.2.2)

private def bivMulTerm (s : ℤ × ℕ × ℕ) (Q : BivPoly) : BivPoly :=
  Q.map fun t => (s.1 * t.1, s.2.1 + t.2.1, s.2.2 + t.2.2)

private def bivMul (P Q : BivPoly) : BivPoly :=
  P.flatMap fun s => bivMulTerm s Q

private def bivPow (P : BivPoly) : ℕ → BivPoly
  | 0 => [(1, 0, 0)]
  | k + 1 => bivMul (bivPow P k) P

private theorem bivEval_append (P Q : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (P ++ Q) F x y = bivEval P F x y + bivEval Q F x y := by
  simp [bivEval]

private theorem bivEval_nil (F : ℕ → ℕ → ℤ) (x y : ℕ) : bivEval [] F x y = 0 := rfl

private theorem bivEval_cons (s : ℤ × ℕ × ℕ) (R : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (s :: R) F x y = s.1 * F (x + s.2.1) (y + s.2.2) + bivEval R F x y := rfl

private theorem bivEval_scale (c : ℤ) (Q : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (bivScale c Q) F x y = c * bivEval Q F x y := by
  induction Q with
  | nil => simp [bivScale, bivEval_nil]
  | cons t Q ih =>
    rw [bivScale, List.map_cons, bivEval_cons, bivEval_cons]
    change c * t.1 * F (x + t.2.1) (y + t.2.2) + bivEval (bivScale c Q) F x y = _
    rw [ih]; ring

private theorem bivEval_mul (P Q : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (bivMul P Q) F x y = bivEval P (fun a b => bivEval Q F a b) x y := by
  induction P with
  | nil => rfl
  | cons s P ih =>
    rw [bivMul, List.flatMap_cons, bivEval_append, bivEval_cons, ← ih]
    clear ih
    congr 1
    induction Q with
    | nil => simp [bivMulTerm, bivEval_nil]
    | cons t Q ihQ =>
      rw [bivMulTerm, List.map_cons, bivEval_cons, bivEval_cons]
      change s.1 * t.1 * F (x + (s.2.1 + t.2.1)) (y + (s.2.2 + t.2.2)) +
        bivEval (bivMulTerm s Q) F x y = _
      rw [ihQ, show x + (s.2.1 + t.2.1) = x + s.2.1 + t.2.1 by omega,
        show y + (s.2.2 + t.2.2) = y + s.2.2 + t.2.2 by omega]
      ring

private theorem bivEval_congr_op {P Q : BivPoly} (h : ∀ F x y, bivEval P F x y = bivEval Q F x y)
    (R : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (bivMul R P) F x y = bivEval (bivMul R Q) F x y := by
  simp only [bivEval_mul]
  induction R with
  | nil => rfl
  | cons s R ih =>
    rw [bivEval_cons, bivEval_cons, h, ih]

private theorem bivEval_mul_comm (P Q : BivPoly) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (bivMul P Q) F x y = bivEval (bivMul Q P) F x y := by
  induction P with
  | nil =>
    simp only [bivMul, List.flatMap_nil, bivEval, List.map_nil, List.sum_nil]
    induction Q with
    | nil => rfl
    | cons t Q ih =>
      simp only [List.flatMap_cons, bivMulTerm, List.map_nil, List.nil_append]
      exact ih
  | cons s P ih =>
    simp only [bivMul, List.flatMap_cons, bivEval_append]
    change bivEval (bivMulTerm s Q) F x y + bivEval (bivMul P Q) F x y = _
    rw [ih]
    clear ih
    induction Q with
    | nil => simp [bivMul, bivMulTerm, bivEval]
    | cons t Q ihQ =>
      simp only [bivMul, List.flatMap_cons, bivMulTerm, List.map_cons, bivEval_append,
        bivEval_cons] at ihQ ⊢
      have hterm : s.1 * t.1 * F (x + (s.2.1 + t.2.1)) (y + (s.2.2 + t.2.2)) =
          t.1 * s.1 * F (x + (t.2.1 + s.2.1)) (y + (t.2.2 + s.2.2)) := by
        rw [mul_comm s.1 t.1, Nat.add_comm s.2.1 t.2.1, Nat.add_comm s.2.2 t.2.2]
      linarith [ihQ, hterm]

private theorem bivDegLe_append {P Q : BivPoly} {D : ℕ}
    (hP : bivDegLe P D) (hQ : bivDegLe Q D) : bivDegLe (P ++ Q) D := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hP t h
  · exact hQ t h

private theorem bivDegLe_mono {P : BivPoly} {D₁ D₂ : ℕ} (h : bivDegLe P D₁) (hle : D₁ ≤ D₂) :
    bivDegLe P D₂ := fun t ht => le_trans (h t ht) hle

private theorem bivDegLe_scale (c : ℤ) {P : BivPoly} {D : ℕ} (hP : bivDegLe P D) :
    bivDegLe (bivScale c P) D := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact hP s hs

private theorem bivDegLe_mul {P Q : BivPoly} {D₁ D₂ : ℕ}
    (hP : bivDegLe P D₁) (hQ : bivDegLe Q D₂) : bivDegLe (bivMul P Q) (D₁ + D₂) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨s, hs, hts⟩
  simp only [bivMulTerm, List.mem_map] at hts
  rcases hts with ⟨r, hr, rfl⟩
  have h1 := hP s hs; have h2 := hQ r hr; dsimp only; omega

private theorem bivDegLe_pow {P : BivPoly} {D : ℕ} (hP : bivDegLe P D) (k : ℕ) :
    bivDegLe (bivPow P k) (k * D) := by
  induction k with
  | zero => intro t ht; simp only [bivPow, List.mem_singleton] at ht; subst ht; simp
  | succ k ih =>
    rw [bivPow, Nat.succ_mul]; exact bivDegLe_mul ih hP

private theorem bivEval_pow_add (P Q : BivPoly) (m : ℕ) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (bivPow (P ++ Q) m) F x y =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℤ) * bivEval (bivMul (bivPow P j) (bivPow Q (m - j))) F x y := by
  induction m generalizing F x y with
  | zero => simp [bivPow, bivMul, bivMulTerm, bivEval]
  | succ m ih =>
    simp only [bivPow, bivEval_mul]
    have hstep : bivEval (bivPow (P ++ Q) m) (fun a b => bivEval (P ++ Q) F a b) x y =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) *
          (bivEval (bivMul (bivPow P (j + 1)) (bivPow Q (m - j))) F x y +
            bivEval (bivMul (bivPow P j) (bivPow Q (m - j + 1))) F x y) := by
      rw [ih]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have h1 : bivEval (bivMul (bivPow P j) (bivPow Q (m - j)))
          (fun a b => bivEval P F a b + bivEval Q F a b) x y =
          bivEval (bivMul (bivPow P j) (bivPow Q (m - j))) (fun a b => bivEval P F a b) x y +
            bivEval (bivMul (bivPow P j) (bivPow Q (m - j))) (fun a b => bivEval Q F a b) x y := by
        generalize bivMul (bivPow P j) (bivPow Q (m - j)) = R
        induction R with
        | nil => simp [bivEval]
        | cons t R ihR =>
          rw [bivEval_cons, bivEval_cons, bivEval_cons, ihR]; ring
      simp only [bivEval_append, h1, bivPow, bivEval_mul]
      congr 1
      have hcomm : ∀ a b, bivEval (bivPow Q (m - j)) (fun u v => bivEval P F u v) a b =
          bivEval P (fun u v => bivEval (bivPow Q (m - j)) F u v) a b := by
        intro a b; rw [← bivEval_mul, bivEval_mul_comm, bivEval_mul]
      generalize bivPow P j = R
      induction R with
      | nil => rfl
      | cons t R ihR =>
        rw [bivEval_cons, bivEval_cons, hcomm, ihR]
    rw [hstep]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (n := m + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    have hs2 : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) *
        bivEval (bivMul (bivPow P j) (bivPow Q (m - j + 1))) F x y =
        bivEval (bivMul (bivPow P 0) (bivPow Q (m + 1))) F x y +
          ∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℤ) *
            bivEval (bivMul (bivPow P (j + 1)) (bivPow Q (m - j))) F x y := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < m := Finset.mem_range.mp hj
      rw [show m - (j + 1) + 1 = m - j by omega]
    have hs1 : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) *
        bivEval (bivMul (bivPow P (j + 1)) (bivPow Q (m - j))) F x y =
        (∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) *
          bivEval (bivMul (bivPow P (j + 1)) (bivPow Q (m - j))) F x y) +
          bivEval (bivMul (bivPow P (m + 1)) (bivPow Q 0)) F x y := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
    have hrhs : ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) (k + 1) : ℤ) *
        bivEval (bivMul (bivPow P (k + 1)) (bivPow Q (m + 1 - (k + 1)))) F x y =
        (∑ k ∈ Finset.range m, ((Nat.choose m k : ℤ) + (Nat.choose m (k + 1) : ℤ)) *
          bivEval (bivMul (bivPow P (k + 1)) (bivPow Q (m - k))) F x y) +
          bivEval (bivMul (bivPow P (m + 1)) (bivPow Q 0)) F x y := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
    simp only [← bivEval_mul]
    rw [hs1, hs2, hrhs]
    simp only [add_mul, Finset.sum_add_distrib, bivPow]
    ring

private def bivXY : BivPoly := [(1, 1, 0), (1, 0, 1)]

private theorem bivEval_pow_XY (m : ℕ) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (bivPow bivXY m) F x y =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * F (x + k) (y + (m - k)) := by
  have hX : ∀ k G a b, bivEval (bivPow [(1, 1, 0)] k) G a b = G (a + k) b := by
    intro k
    induction k with
    | zero => intro G a b; simp [bivPow, bivEval]
    | succ k ih =>
      intro G a b
      rw [bivPow, bivEval_mul, ih]; simp [bivEval, Nat.add_assoc]
  have hY : ∀ k G a b, bivEval (bivPow [(1, 0, 1)] k) G a b = G a (b + k) := by
    intro k
    induction k with
    | zero => intro G a b; simp [bivPow, bivEval]
    | succ k ih =>
      intro G a b
      rw [bivPow, bivEval_mul, ih]; simp [bivEval, Nat.add_assoc]
  change bivEval (bivPow ([(1, 1, 0)] ++ [(1, 0, 1)]) m) F x y = _
  rw [bivEval_pow_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bivEval_mul, hX, hY]

private def inHopfCoideal (p e D : ℕ) (F : ℕ → ℕ → ℤ) (val : ℤ) : Prop :=
  ∃ (R0 : BivPoly) (P Q : ℕ → BivPoly),
    bivDegLe R0 D ∧
    (∀ d ∈ Finset.Icc 1 e, p ^ (d + 1) ≤ D ∧
      bivDegLe (P d) (D - p ^ (d + 1)) ∧ bivDegLe (Q d) (D - p ^ (d + 1))) ∧
    val = ((p ^ e : ℕ) : ℤ) * bivEval R0 F 0 0 +
      ∑ d ∈ Finset.Icc 1 e, ((p ^ (e - d) : ℕ) : ℤ) *
        (bivEval (P d) (fun a b => F (a + p ^ (d + 1)) b - F (a + p ^ d) b) 0 0 +
          bivEval (Q d) (fun a b => F a (b + p ^ (d + 1)) - F a (b + p ^ d)) 0 0)

private def isHopfCoidealPoly (p e D : ℕ) (U : BivPoly) : Prop :=
  bivDegLe U D ∧ ∃ (R0 : BivPoly) (P Q : ℕ → BivPoly),
    bivDegLe R0 D ∧
    (∀ d ∈ Finset.Icc 1 e,
      bivDegLe (P d) (D - p ^ (d + 1)) ∧ bivDegLe (Q d) (D - p ^ (d + 1))) ∧
    ∀ (F : ℕ → ℕ → ℤ) (x y : ℕ),
      bivEval U F x y = ((p ^ e : ℕ) : ℤ) * bivEval R0 F x y +
        ∑ d ∈ Finset.Icc 1 e, ((p ^ (e - d) : ℕ) : ℤ) *
          (bivEval (P d) (fun a b => F (a + p ^ (d + 1)) b - F (a + p ^ d) b) x y +
            bivEval (Q d) (fun a b => F a (b + p ^ (d + 1)) - F a (b + p ^ d)) x y)

private def deltaX (p d : ℕ) : BivPoly := [(1, p ^ (d + 1), 0), (-1, p ^ d, 0)]
private def deltaY (p d : ℕ) : BivPoly := [(1, 0, p ^ (d + 1)), (-1, 0, p ^ d)]

private theorem bivEval_deltaX (p d : ℕ) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (deltaX p d) F x y = F (x + p ^ (d + 1)) y - F (x + p ^ d) y := by
  simp [deltaX, bivEval]; ring

private theorem bivEval_deltaY (p d : ℕ) (F : ℕ → ℕ → ℤ) (x y : ℕ) :
    bivEval (deltaY p d) F x y = F x (y + p ^ (d + 1)) - F x (y + p ^ d) := by
  simp [deltaY, bivEval]; ring

private theorem hopf_add {p e D : ℕ} {U₁ U₂ : BivPoly}
    (h₁ : isHopfCoidealPoly p e D U₁) (h₂ : isHopfCoidealPoly p e D U₂) :
    isHopfCoidealPoly p e D (U₁ ++ U₂) := by
  obtain ⟨hd₁, R₁, P₁, Q₁, hR₁, hPQ₁, he₁⟩ := h₁
  obtain ⟨hd₂, R₂, P₂, Q₂, hR₂, hPQ₂, he₂⟩ := h₂
  refine ⟨bivDegLe_append hd₁ hd₂, R₁ ++ R₂, fun d => P₁ d ++ P₂ d, fun d => Q₁ d ++ Q₂ d,
    bivDegLe_append hR₁ hR₂, fun d hd => ⟨bivDegLe_append (hPQ₁ d hd).1 (hPQ₂ d hd).1,
      bivDegLe_append (hPQ₁ d hd).2 (hPQ₂ d hd).2⟩, fun F x y => ?_⟩
  simp only [bivEval_append, he₁, he₂, mul_add, Finset.sum_add_distrib]
  ring

private theorem hopf_congr {p e D : ℕ} {U₁ U₂ : BivPoly}
    (hd₂ : bivDegLe U₂ D) (heq : ∀ F x y, bivEval U₂ F x y = bivEval U₁ F x y)
    (h₁ : isHopfCoidealPoly p e D U₁) : isHopfCoidealPoly p e D U₂ := by
  obtain ⟨_, R, P, Q, hR, hPQ, he⟩ := h₁
  exact ⟨hd₂, R, P, Q, hR, hPQ, fun F x y => (heq F x y).trans (he F x y)⟩

private theorem hopf_mono {p e D₁ D₂ : ℕ} (hle : D₁ ≤ D₂) {U : BivPoly}
    (h : isHopfCoidealPoly p e D₁ U) : isHopfCoidealPoly p e D₂ U := by
  obtain ⟨hd, R, P, Q, hR, hPQ, he⟩ := h
  exact ⟨bivDegLe_mono hd hle, R, P, Q, bivDegLe_mono hR hle,
    fun d hdm => ⟨bivDegLe_mono (hPQ d hdm).1 (Nat.sub_le_sub_right hle _),
      bivDegLe_mono (hPQ d hdm).2 (Nat.sub_le_sub_right hle _)⟩, he⟩

private theorem hopf_mul_left {p e D₁ D₂ : ℕ} (hD : p ^ (e + 1) ≤ D₂) {G U : BivPoly}
    (hG : bivDegLe G D₁) (hU : isHopfCoidealPoly p e D₂ U) :
    isHopfCoidealPoly p e (D₁ + D₂) (bivMul G U) := by
  have hp_pos : ∀ d ∈ Finset.Icc 1 e, p ^ (d + 1) ≤ D₂ := by
    intro d hd
    have hde : d ≤ e := (Finset.mem_Icc.mp hd).2
    by_cases hp0 : p = 0
    · subst hp0; simp at hD ⊢
    · exact le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp0) (by omega)) hD
  obtain ⟨hdU, R, P, Q, hR, hPQ, he⟩ := hU
  refine ⟨bivDegLe_mul hG hdU, bivMul G R, fun d => bivMul G (P d), fun d => bivMul G (Q d),
    bivDegLe_mul hG hR, fun d hd => ?_, fun F x y => ?_⟩
  · have hsub : D₁ + (D₂ - p ^ (d + 1)) = D₁ + D₂ - p ^ (d + 1) :=
      (Nat.add_sub_assoc (hp_pos d hd) D₁).symm
    rw [← hsub]
    exact ⟨bivDegLe_mul hG (hPQ d hd).1, bivDegLe_mul hG (hPQ d hd).2⟩
  · clear hG
    simp only [bivEval_mul]
    induction G with
    | nil => simp [bivEval]
    | cons s G ih =>
      rw [bivEval_cons, he, ih]
      simp only [bivEval_cons, mul_add, Finset.mul_sum]
      have hrearr : ∀ a b c d : ℤ, a + b + (c + d) = (a + c) + (b + d) :=
        fun _ _ _ _ => by ring
      rw [hrearr]
      congr 1
      · ring
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => by ring

private theorem hopf_scale_p {p e D : ℕ} {U : BivPoly} (h : isHopfCoidealPoly p e D U) :
    isHopfCoidealPoly p (e + 1) D (bivScale (p : ℤ) U) := by
  obtain ⟨hd, R, P, Q, hR, hPQ, he⟩ := h
  refine ⟨bivDegLe_scale _ hd, R, fun d => if d ≤ e then P d else [],
    fun d => if d ≤ e then Q d else [], hR, fun d hdm => ?_, fun F x y => ?_⟩
  · by_cases hde : d ≤ e
    · simp [hde, (hPQ d (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdm).1, hde⟩)).1,
        (hPQ d (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdm).1, hde⟩)).2]
    · simp [hde, bivDegLe]
  · rw [bivEval_scale, he]
    have hsplit : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [show ¬ e + 1 ≤ e by omega, ↓reduceIte]
    have hnil : ∀ G : ℕ → ℕ → ℤ, bivEval [] G x y = 0 := fun _ => rfl
    simp only [hnil]
    simp only [add_zero, mul_zero, zero_add, mul_add, Finset.mul_sum]
    congr 1
    · rw [pow_succ, Nat.cast_mul]; ring
    · refine Finset.sum_congr rfl fun d hdm => ?_
      have hde : d ≤ e := (Finset.mem_Icc.mp hdm).2
      rw [if_pos hde, if_pos hde, show e + 1 - d = (e - d) + 1 by omega]
      push_cast [pow_succ']
      ring

private theorem finset_Icc_eq_range' (m : ℕ) :
    Finset.Icc 1 m = ⟨↑(List.range' 1 m), List.nodup_range'⟩ := by
  ext j
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩
  · intro h; rcases List.mem_range'.mp h with ⟨i, hi, rfl⟩; omega

private theorem hopf_pow_p_add {p e D : ℕ} (hp : Nat.Prime p) (hD : p ^ (e + 1) ≤ D)
    {A B : BivPoly} (hA : isHopfCoidealPoly p e D A) (hB : isHopfCoidealPoly p e D B)
    (hAp : isHopfCoidealPoly p (e + 1) (p * D) (bivPow A p))
    (hBp : isHopfCoidealPoly p (e + 1) (p * D) (bivPow B p)) :
    isHopfCoidealPoly p (e + 1) (p * D) (bivPow (A ++ B) p) := by
  have hmid : ∀ j ∈ Finset.Icc 1 (p - 1),
      isHopfCoidealPoly p (e + 1) (p * D)
        (bivScale (Nat.choose p j : ℤ) (bivMul (bivPow A j) (bivPow B (p - j)))) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hlt : j < p := by omega
    rcases prime_dvd_choose hp (by omega) hlt with ⟨q, hq⟩
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    have hA1 : isHopfCoidealPoly p e ((t + 1) * D) (bivPow A (t + 1)) := by
      have : t * D + D = (t + 1) * D := by ring
      rw [← this]; exact hopf_mul_left hD (bivDegLe_pow hA.1 t) hA
    have hAB : isHopfCoidealPoly p e (p * D)
        (bivMul (bivPow A (t + 1)) (bivPow B (p - (t + 1)))) := by
      have hdeg : (p - (t + 1)) * D + (t + 1) * D = p * D := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hABdeg : bivDegLe (bivMul (bivPow A (t + 1)) (bivPow B (p - (t + 1)))) (p * D) := by
        rw [← hdeg, Nat.add_comm ((p - (t + 1)) * D)]
        exact bivDegLe_mul hA1.1 (bivDegLe_pow hB.1 _)
      refine hopf_congr hABdeg
        (fun F x y => bivEval_mul_comm _ _ F x y) ?_
      rw [← hdeg]
      exact hopf_mul_left (le_trans hD (Nat.le_mul_of_pos_left D (Nat.succ_pos t)))
        (bivDegLe_pow hB.1 _) hA1
    have hsc := hopf_scale_p hAB
    have hscq : isHopfCoidealPoly p (e + 1) (p * D)
        (bivMul [(q, 0, 0)]
          (bivScale (p : ℤ) (bivMul (bivPow A (t + 1)) (bivPow B (p - (t + 1)))))) := by
      have h0 : 0 + p * D = p * D := zero_add _
      have hpD : p ^ (e + 2) ≤ p * D := by rw [pow_succ']; exact Nat.mul_le_mul_left p hD
      have hq0 : bivDegLe [(q, 0, 0)] 0 := fun s hs => by
        simp only [List.mem_singleton] at hs; subst hs; simp
      have hm0 := hopf_mul_left hpD hq0 hsc
      rwa [h0] at hm0
    refine hopf_congr (bivDegLe_scale _ hAB.1) (fun F x y => ?_) hscq
    rw [bivEval_scale, hq, Nat.cast_mul, bivEval_mul (P := [(q, 0, 0)]), bivEval_cons,
      bivEval_nil, add_zero, add_zero, add_zero, bivEval_scale]
    ring
  have hsum_list : ∀ S : List ℕ, (∀ j ∈ S, j ∈ Finset.Icc 1 (p - 1)) →
      isHopfCoidealPoly p (e + 1) (p * D)
        (S.flatMap fun j =>
          bivScale (Nat.choose p j : ℤ) (bivMul (bivPow A j) (bivPow B (p - j)))) := by
    intro S
    induction S with
    | nil =>
      intro _
      exact ⟨by simp [bivDegLe], [], fun _ => [], fun _ => [], by simp [bivDegLe],
        fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩, fun _ _ _ => by simp [bivEval]⟩
    | cons j S ih =>
      intro hS
      exact hopf_add (hmid j (hS j List.mem_cons_self))
        (ih fun i hi => hS i (List.mem_cons_of_mem j hi))
  let Lmid := List.range' 1 (p - 1)
  have hLmid : isHopfCoidealPoly p (e + 1) (p * D)
      (Lmid.flatMap fun j =>
        bivScale (Nat.choose p j : ℤ) (bivMul (bivPow A j) (bivPow B (p - j)))) := by
    refine hsum_list Lmid fun j hj => ?_
    rcases List.mem_range'.mp hj with ⟨_ir, _hir, rfl⟩
    refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htot := hopf_add (hopf_add hBp hAp) hLmid
  refine hopf_congr (bivDegLe_pow (bivDegLe_append hA.1 hB.1) p) (fun F x y => ?_) htot
  rw [bivEval_pow_add, bivEval_append, bivEval_append]
  have hdecomp : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have := hp.two_le; omega
  rw [hdecomp, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; have := hp.two_le; omega)]
  have h0 : (Nat.choose p 0 : ℤ) * bivEval (bivMul (bivPow A 0) (bivPow B (p - 0))) F x y =
      bivEval (bivPow B p) F x y := by
    simp [bivPow, bivEval_mul, bivEval_cons, bivEval_nil]
  have hp' : (Nat.choose p p : ℤ) * bivEval (bivMul (bivPow A p) (bivPow B (p - p))) F x y =
      bivEval (bivPow A p) F x y := by
    rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, bivEval_mul_comm]
    simp only [bivPow, bivEval_mul]; simp [bivEval]
  have hflat : bivEval (Lmid.flatMap fun j =>
      bivScale (Nat.choose p j : ℤ) (bivMul (bivPow A j) (bivPow B (p - j)))) F x y =
      ∑ j ∈ Finset.Icc 1 (p - 1), (Nat.choose p j : ℤ) *
        bivEval (bivMul (bivPow A j) (bivPow B (p - j))) F x y := by
    have hfeq : Finset.Icc 1 (p - 1) = ⟨↑Lmid, List.nodup_range'⟩ := finset_Icc_eq_range' (p - 1)
    rw [hfeq]
    change bivEval _ F x y = (Lmid.map fun j => (Nat.choose p j : ℤ) *
      bivEval (bivMul (bivPow A j) (bivPow B (p - j))) F x y).sum
    generalize Lmid = S
    induction S with
    | nil => simp [bivEval]
    | cons j S ih => simp [bivEval_append, bivEval_scale, ih]
  rw [h0, hp', hflat]; ring

private theorem delta_pow_p {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    isHopfCoidealPoly p (e + 1) (p ^ (e + 2)) (bivPow (deltaX p e) p) ∧
      isHopfCoidealPoly p (e + 1) (p ^ (e + 2)) (bivPow (deltaY p e) p) := by
  have hgenX : ∀ d ∈ Finset.Icc 1 (e + 1), ∀ (H : BivPoly),
      bivDegLe H (p ^ (e + 2) - p ^ (d + 1)) →
      isHopfCoidealPoly p (e + 1) (p ^ (e + 2))
        (bivScale ((p ^ (e + 1 - d) : ℕ) : ℤ) (bivMul H (deltaX p d))) := by
    intro d hd H hH
    have hde : d ≤ e + 1 := (Finset.mem_Icc.mp hd).2
    have hdeg_d : bivDegLe (deltaX p d) (p ^ (d + 1)) := by
      intro t ht
      simp only [deltaX, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp
      · simpa using Nat.pow_le_pow_right hp.pos (by omega)
    have htot : bivDegLe (bivScale ((p ^ (e + 1 - d) : ℕ) : ℤ) (bivMul H (deltaX p d)))
        (p ^ (e + 2)) := by
      refine bivDegLe_scale _ (bivDegLe_mono (bivDegLe_mul hH hdeg_d) ?_)
      exact le_of_eq (Nat.sub_add_cancel (Nat.pow_le_pow_right hp.pos (by omega)))
    refine ⟨htot, [], fun i => if i = d then H else [], fun _ => [],
      by simp [bivDegLe], fun i _ => by
        by_cases hid : i = d
        · subst hid; simp only [↓reduceIte]; exact ⟨hH, by simp [bivDegLe]⟩
        · simp [hid, bivDegLe],
      fun F x y => ?_⟩
    rw [bivEval_scale, bivEval_mul, Finset.sum_eq_single d]
    · simp only [↓reduceIte, bivEval_deltaX]; simp [bivEval]
    · intro i _ hid; simp [hid, bivEval]
    · intro hmem; exact absurd hd hmem
  have hgenY : ∀ d ∈ Finset.Icc 1 (e + 1), ∀ (H : BivPoly),
      bivDegLe H (p ^ (e + 2) - p ^ (d + 1)) →
      isHopfCoidealPoly p (e + 1) (p ^ (e + 2))
        (bivScale ((p ^ (e + 1 - d) : ℕ) : ℤ) (bivMul H (deltaY p d))) := by
    intro d hd H hH
    have hde : d ≤ e + 1 := (Finset.mem_Icc.mp hd).2
    have hdeg_d : bivDegLe (deltaY p d) (p ^ (d + 1)) := by
      intro t ht
      simp only [deltaY, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp
      · simpa using Nat.pow_le_pow_right hp.pos (by omega)
    have htot : bivDegLe (bivScale ((p ^ (e + 1 - d) : ℕ) : ℤ) (bivMul H (deltaY p d)))
        (p ^ (e + 2)) :=
      bivDegLe_scale _ (bivDegLe_mono (bivDegLe_mul hH hdeg_d)
        (le_of_eq (Nat.sub_add_cancel (Nat.pow_le_pow_right hp.pos (by omega)))))
    refine ⟨htot, [], fun _ => [], fun i => if i = d then H else [],
      by simp [bivDegLe], fun i _ => by
        by_cases hid : i = d
        · subst hid; simp only [↓reduceIte]; exact ⟨by simp [bivDegLe], hH⟩
        · simp [hid, bivDegLe],
      fun F x y => ?_⟩
    rw [bivEval_scale, bivEval_mul, Finset.sum_eq_single d]
    · simp only [↓reduceIte, bivEval_deltaY]; simp [bivEval]
    · intro i _ hid; simp [hid, bivEval]
    · intro hmem; exact absurd hd hmem
  have hdeg_dX : bivDegLe (bivPow (deltaX p e) p) (p ^ (e + 2)) := by
    rw [show p ^ (e + 2) = p * p ^ (e + 1) from pow_succ' p (e + 1)]
    refine bivDegLe_pow (fun t ht => ?_) p
    simp only [deltaX, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp
    · simpa using Nat.pow_le_pow_right hp.pos (by omega)
  have hdeg_dY : bivDegLe (bivPow (deltaY p e) p) (p ^ (e + 2)) := by
    rw [show p ^ (e + 2) = p * p ^ (e + 1) from pow_succ' p (e + 1)]
    refine bivDegLe_pow (fun t ht => ?_) p
    simp only [deltaY, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp
    · simpa using Nat.pow_le_pow_right hp.pos (by omega)
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have h2le : 2 ^ e ≤ 2 ^ (e + 2) - 2 ^ (e + 1) := by
      have : 2 ^ (e + 2) = 2 * 2 ^ (e + 1) := pow_succ' 2 (e + 1)
      have : 2 ^ (e + 1) = 2 * 2 ^ e := pow_succ' 2 e
      omega
    have htopX := hgenX (e + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) [(1, 0, 0)]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp)
    have hbotX := hgenX e (Finset.mem_Icc.mpr ⟨he, by omega⟩) [(-1, 2 ^ e, 0)]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simpa using h2le)
    have htopY := hgenY (e + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) [(1, 0, 0)]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp)
    have hbotY := hgenY e (Finset.mem_Icc.mpr ⟨he, by omega⟩) [(-1, 0, 2 ^ e)]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simpa using h2le)
    refine ⟨hopf_congr hdeg_dX (fun F x y => ?_) (hopf_add htopX hbotX),
      hopf_congr hdeg_dY (fun F x y => ?_) (hopf_add htopY hbotY)⟩
    · have h1 : 2 ^ (e + 1) + 2 ^ (e + 1) = 2 ^ (e + 2) := by rw [pow_succ 2 (e + 1)]; omega
      have h2 : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ 2 e]; omega
      have h3 : 2 ^ e + 2 ^ (e + 1) = 2 ^ (e + 1) + 2 ^ e := Nat.add_comm _ _
      rw [bivPow, bivPow, bivPow, bivEval_mul, bivEval_mul, bivEval_append, bivEval_scale,
        bivEval_scale, bivEval_mul, bivEval_mul, show e + 1 - (e + 1) = 0 by omega,
        show e + 1 - e = 1 by omega, pow_zero, pow_one]
      simp only [bivEval_cons, bivEval_nil, bivEval_deltaX, add_zero, Nat.add_assoc, h1, h2, h3]
      push_cast; ring
    · have h1 : 2 ^ (e + 1) + 2 ^ (e + 1) = 2 ^ (e + 2) := by rw [pow_succ 2 (e + 1)]; omega
      have h2 : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ 2 e]; omega
      have h3 : 2 ^ e + 2 ^ (e + 1) = 2 ^ (e + 1) + 2 ^ e := Nat.add_comm _ _
      rw [bivPow, bivPow, bivPow, bivEval_mul, bivEval_mul, bivEval_append, bivEval_scale,
        bivEval_scale, bivEval_mul, bivEval_mul, show e + 1 - (e + 1) = 0 by omega,
        show e + 1 - e = 1 by omega, pow_zero, pow_one]
      simp only [bivEval_cons, bivEval_nil, bivEval_deltaY, add_zero, Nat.add_assoc, h1, h2, h3]
      push_cast; ring
  · have hquot : ∀ j ∈ Finset.Icc 1 (p - 1), ∃ q : ℤ,
        (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) = (p : ℤ) * q := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      rcases prime_dvd_choose hp hj'.1 (by have := hp.pos; omega) with ⟨c, hc⟩
      exact ⟨(c : ℤ) * (-1 : ℤ) ^ (p - j), by rw [hc, Nat.cast_mul, mul_assoc]⟩
    let qfn : ℕ → ℤ := fun j =>
      ((Nat.choose p j / p : ℕ) : ℤ) * (-1 : ℤ) ^ (p - j)
    have hqfn : ∀ j ∈ Finset.Icc 1 (p - 1),
        (p : ℤ) * qfn j = (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hdvd := prime_dvd_choose hp hj'.1 (by have := hp.pos; omega)
      simp only [qfn, ← mul_assoc]
      congr 1
      exact_mod_cast Nat.mul_div_cancel' hdvd
    let HX : BivPoly := (List.range' 1 (p - 1)).flatMap fun j =>
      (List.range j).map fun i =>
        (qfn j, i * p ^ (e + 1) + (p - 1 - i) * p ^ e, 0)
    let HY : BivPoly := (List.range' 1 (p - 1)).flatMap fun j =>
      (List.range j).map fun i =>
        (qfn j, 0, i * p ^ (e + 1) + (p - 1 - i) * p ^ e)
    have hdeg_bound : ∀ j ∈ List.range' 1 (p - 1), ∀ i ∈ List.range j,
        i * p ^ (e + 1) + (p - 1 - i) * p ^ e ≤ p ^ (e + 2) - p ^ (e + 1) := by
      intro j hj i hi
      rcases List.mem_range'.mp hj with ⟨_ir, _hir, rfl⟩
      rw [List.mem_range] at hi
      have hi_le : i ≤ p - 2 := by omega
      have hpe : p ^ e ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have hsub : p ^ (e + 2) - p ^ (e + 1) = (p - 1) * p ^ (e + 1) := by
        rw [pow_succ', Nat.sub_one_mul]
      rw [hsub]
      have hstep : i * p ^ (e + 1) + (p - 1 - i) * p ^ e ≤
          i * p ^ (e + 1) + (p - 1 - i) * p ^ (e + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hpe) _
      refine le_trans hstep ?_
      rw [← add_mul, Nat.add_sub_of_le (by omega)]
    have hHX : bivDegLe HX (p ^ (e + 2) - p ^ (e + 1)) := by
      intro t ht
      rcases List.mem_flatMap.mp ht with ⟨j, hj, htj⟩
      rcases List.mem_map.mp htj with ⟨i, hi, rfl⟩
      simpa using hdeg_bound j hj i hi
    have hHY : bivDegLe HY (p ^ (e + 2) - p ^ (e + 1)) := by
      intro t ht
      rcases List.mem_flatMap.mp ht with ⟨j, hj, htj⟩
      rcases List.mem_map.mp htj with ⟨i, hi, rfl⟩
      simpa using hdeg_bound j hj i hi
    have hsum_alt : ∑ j ∈ Finset.Icc 1 (p - 1), (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) = 0 := by
      have h0 : (0 : ℤ) = ∑ j ∈ Finset.range (p + 1),
          (Nat.choose p j : ℤ) * (1 : ℤ) ^ j * (-1 : ℤ) ^ (p - j) := by
        have := add_pow (1 : ℤ) (-1 : ℤ) p
        rw [add_neg_cancel, zero_pow hp.ne_zero] at this
        rw [this]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hdec : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        have := hp.two_le; omega
      rw [hdec, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; have := hp.two_le; omega)] at h0
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        hodd.neg_one_pow, Nat.choose_self, Nat.sub_self, one_pow, mul_one] at h0
      linarith
    have htele : ∀ (g : ℕ → ℤ) (j : ℕ), j ≤ p - 1 →
        (∑ i ∈ Finset.range j,
          (g ((i + 1) * p ^ (e + 1) + (p - 1 - i) * p ^ e) -
            g (i * p ^ (e + 1) + (p - i) * p ^ e))) =
        g (j * p ^ (e + 1) + (p - j) * p ^ e) - g (p * p ^ e) := by
      intro g j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, ih (by omega)]
        have hmatch : p - 1 - j = p - (j + 1) := by omega
        rw [hmatch]; ring
    have halg : ∀ g : ℕ → ℤ,
        ∑ j ∈ Finset.range (p + 1),
          (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) * g (j * p ^ (e + 1) + (p - j) * p ^ e) =
        (g (p ^ (e + 2)) - g (p ^ (e + 1))) +
          (p : ℤ) * ((List.range' 1 (p - 1)).flatMap fun j =>
            (List.range j).map fun i =>
              qfn j * (g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ (e + 1)) -
                g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ e))).sum := by
      intro g
      have hdec : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        have := hp.two_le; omega
      rw [hdec, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; have := hp.two_le; omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hodd.neg_one_pow,
        zero_mul, zero_add, Nat.choose_self, Nat.sub_self, pow_zero, add_zero,
        ← pow_succ' p e, ← pow_succ' p (e + 1)]
      have hflat : (p : ℤ) * ((List.range' 1 (p - 1)).flatMap fun j =>
          (List.range j).map fun i =>
            qfn j * (g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ (e + 1)) -
              g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ e))).sum =
          ∑ j ∈ Finset.Icc 1 (p - 1),
            (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) *
              (g (j * p ^ (e + 1) + (p - j) * p ^ e) - g (p ^ (e + 1))) := by
        have hfeq : Finset.Icc 1 (p - 1) = ⟨↑(List.range' 1 (p - 1)), List.nodup_range'⟩ :=
          finset_Icc_eq_range' (p - 1)
        have hlist : ∀ S : List ℕ, (∀ j ∈ S, j ∈ Finset.Icc 1 (p - 1)) →
            (p : ℤ) * (S.flatMap fun j => (List.range j).map fun i =>
              qfn j * (g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ (e + 1)) -
                g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ e))).sum =
            (S.map fun j => (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) *
              (g (j * p ^ (e + 1) + (p - j) * p ^ e) - g (p ^ (e + 1)))).sum := by
          intro S
          induction S with
          | nil => intro _; simp
          | cons j S ihS =>
            intro hS
            have hj := hS j List.mem_cons_self
            have hjl : j ≤ p - 1 := (Finset.mem_Icc.mp hj).2
            simp only [List.flatMap_cons, List.sum_append, mul_add, List.map_cons, List.sum_cons,
              ihS fun k hk => hS k (List.mem_cons_of_mem j hk)]
            congr 1
            have hinner : ((List.range j).map fun i =>
                qfn j * (g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ (e + 1)) -
                  g (i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ e))).sum =
                qfn j * ∑ i ∈ Finset.range j,
                  (g ((i + 1) * p ^ (e + 1) + (p - 1 - i) * p ^ e) -
                    g (i * p ^ (e + 1) + (p - i) * p ^ e)) := by
              rw [Finset.mul_sum]
              have hr : ∑ i ∈ Finset.range j,
                  qfn j * (g ((i + 1) * p ^ (e + 1) + (p - 1 - i) * p ^ e) -
                    g (i * p ^ (e + 1) + (p - i) * p ^ e)) =
                  ((List.range j).map fun i =>
                    qfn j * (g ((i + 1) * p ^ (e + 1) + (p - 1 - i) * p ^ e) -
                      g (i * p ^ (e + 1) + (p - i) * p ^ e))).sum := by
                rfl
              rw [hr]
              congr 1
              refine List.map_congr_left fun i hi => ?_
              have hilt : i < j := List.mem_range.mp hi
              have h1 : i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ (e + 1) =
                  (i + 1) * p ^ (e + 1) + (p - 1 - i) * p ^ e := by ring
              have h2 : i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ e =
                  i * p ^ (e + 1) + (p - i) * p ^ e := by
                have hsub : (p - 1 - i) + 1 = p - i := by omega
                calc i * p ^ (e + 1) + (p - 1 - i) * p ^ e + p ^ e
                    = i * p ^ (e + 1) + ((p - 1 - i) + 1) * p ^ e := by ring
                  _ = i * p ^ (e + 1) + (p - i) * p ^ e := by rw [hsub]
              rw [h1, h2]
            rw [hinner, htele g j hjl, ← mul_assoc, hqfn j hj, pow_succ' p e]
        rw [hlist _ fun j hj => by
          rcases List.mem_range'.mp hj with ⟨i, hi, rfl⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfeq]
        rfl
      rw [hflat]
      have hsplit : ∑ j ∈ Finset.Icc 1 (p - 1),
          (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) *
            (g (j * p ^ (e + 1) + (p - j) * p ^ e) - g (p ^ (e + 1))) =
          (∑ j ∈ Finset.Icc 1 (p - 1),
            (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) * g (j * p ^ (e + 1) + (p - j) * p ^ e)) -
          (∑ j ∈ Finset.Icc 1 (p - 1), (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j)) *
            g (p ^ (e + 1)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hsplit, hsum_alt, zero_mul, sub_zero]; ring
    have hpow1X : ∀ k (c : ℤ) (a : ℕ) G u v,
        bivEval (bivPow [(c, a, 0)] k) G u v = c ^ k * G (u + k * a) v := by
      intro k c a
      induction k with
      | zero => intro G u v; simp [bivPow, bivEval]
      | succ k ih =>
        intro G u v
        rw [bivPow, bivEval_mul, ih]
        simp only [bivEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          pow_succ, Nat.succ_mul]
        rw [show u + k * a + a = u + (k * a + a) by omega]; ring
    have hpow1Y : ∀ k (c : ℤ) (a : ℕ) G u v,
        bivEval (bivPow [(c, 0, a)] k) G u v = c ^ k * G u (v + k * a) := by
      intro k c a
      induction k with
      | zero => intro G u v; simp [bivPow, bivEval]
      | succ k ih =>
        intro G u v
        rw [bivPow, bivEval_mul, ih]
        simp only [bivEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          pow_succ, Nat.succ_mul]
        rw [show v + k * a + a = v + (k * a + a) by omega]; ring
    have htopX := hgenX (e + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) [(1, 0, 0)]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp)
    have hbotX := hgenX e (Finset.mem_Icc.mpr ⟨he, by omega⟩) HX hHX
    have htopY := hgenY (e + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) [(1, 0, 0)]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp)
    have hbotY := hgenY e (Finset.mem_Icc.mpr ⟨he, by omega⟩) HY hHY
    refine ⟨hopf_congr hdeg_dX (fun F x y => ?_) (hopf_add htopX hbotX),
      hopf_congr hdeg_dY (fun F x y => ?_) (hopf_add htopY hbotY)⟩
    · change bivEval (bivPow ([(1, p ^ (e + 1), 0)] ++ [(-1, p ^ e, 0)]) p) F x y = _
      rw [bivEval_pow_add]
      have hl : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℤ) *
          bivEval (bivMul (bivPow [(1, p ^ (e + 1), 0)] j) (bivPow [(-1, p ^ e, 0)] (p - j))) F x y
          = ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) *
              F (x + (j * p ^ (e + 1) + (p - j) * p ^ e)) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bivEval_mul, hpow1X, one_pow, one_mul, hpow1X, Nat.add_assoc]; ring
      rw [hl, halg (fun a => F (x + a) y), bivEval_append, bivEval_scale, bivEval_scale,
        bivEval_mul, bivEval_mul, show e + 1 - (e + 1) = 0 by omega,
        show e + 1 - e = 1 by omega, pow_zero, pow_one, Nat.cast_one, one_mul]
      congr 1
      · rw [bivEval_cons, bivEval_nil, add_zero, add_zero, add_zero, bivEval_deltaX, one_mul]
      · congr 1
        simp only [bivEval_deltaX]
        simp only [HX, bivEval, List.map_flatMap]
        congr 1
        refine List.flatMap_congr fun j _ => ?_
        simp only [List.map_map]
        exact List.map_congr_left fun i _ => by simp only [Function.comp, add_zero, Nat.add_assoc]
    · change bivEval (bivPow ([(1, 0, p ^ (e + 1))] ++ [(-1, 0, p ^ e)]) p) F x y = _
      rw [bivEval_pow_add]
      have hl : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℤ) *
          bivEval (bivMul (bivPow [(1, 0, p ^ (e + 1))] j) (bivPow [(-1, 0, p ^ e)] (p - j))) F x y
          = ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℤ) * (-1 : ℤ) ^ (p - j) *
              F x (y + (j * p ^ (e + 1) + (p - j) * p ^ e)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bivEval_mul, hpow1Y, one_pow, one_mul, hpow1Y, Nat.add_assoc]; ring
      rw [hl, halg (fun b => F x (y + b)), bivEval_append, bivEval_scale, bivEval_scale,
        bivEval_mul, bivEval_mul, show e + 1 - (e + 1) = 0 by omega,
        show e + 1 - e = 1 by omega, pow_zero, pow_one, Nat.cast_one, one_mul]
      congr 1
      · rw [bivEval_cons, bivEval_nil, add_zero, add_zero, add_zero, bivEval_deltaY, one_mul]
      · congr 1
        simp only [bivEval_deltaY]
        simp only [HY, bivEval, List.map_flatMap]
        congr 1
        refine List.flatMap_congr fun j _ => ?_
        simp only [List.map_map]
        exact List.map_congr_left fun i _ => by simp only [Function.comp, add_zero, Nat.add_assoc]

private theorem hopf_pow_p {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) {U : BivPoly}
    (hU : isHopfCoidealPoly p e (p ^ (e + 1)) U) :
    isHopfCoidealPoly p (e + 1) (p ^ (e + 2)) (bivPow U p) := by
  set D := p ^ (e + 1)
  have hpD : p * D = p ^ (e + 2) := (pow_succ' p (e + 1)).symm
  obtain ⟨hdU, R0, P, Q, hR0, hPQ, heval⟩ := hU
  have hsingle_scale : ∀ (m : ℕ), e ≤ m → ∀ (G : BivPoly), bivDegLe G D →
      isHopfCoidealPoly p (e + 1) (p * D) (bivPow (bivScale ((p ^ m : ℕ) : ℤ) G) p) := by
    intro m hme G hG
    have hpow_sc : ∀ k F x y, bivEval (bivPow (bivScale ((p ^ m : ℕ) : ℤ) G) k) F x y =
        ((p ^ (m * k) : ℕ) : ℤ) * bivEval (bivPow G k) F x y := by
      intro k
      induction k with
      | zero => intro F x y; simp [bivPow, bivEval]
      | succ k ih =>
        intro F x y
        rw [bivPow, bivEval_mul, ih, bivPow, bivEval_mul]
        have : ∀ a b, bivEval (bivScale ((p ^ m : ℕ) : ℤ) G) F a b =
            ((p ^ m : ℕ) : ℤ) * bivEval G F a b := fun a b => bivEval_scale _ _ F a b
        have hpull : ∀ H, bivEval H (fun a b => ((p ^ m : ℕ) : ℤ) * bivEval G F a b) x y =
            ((p ^ m : ℕ) : ℤ) * bivEval H (fun a b => bivEval G F a b) x y := by
          intro H
          induction H with
          | nil => simp [bivEval]
          | cons s H ihH => rw [bivEval_cons, bivEval_cons, ihH]; ring
        simp only [this, hpull, Nat.mul_succ, pow_add, Nat.cast_mul]; ring
    have hm : e + 1 ≤ m * p := by have := hp.two_le; nlinarith
    refine ⟨bivDegLe_pow (bivDegLe_scale _ hG) p,
      bivScale ((p ^ (m * p - (e + 1)) : ℕ) : ℤ) (bivPow G p),
      fun _ => [], fun _ => [], bivDegLe_scale _ (bivDegLe_pow hG p),
      fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩, fun F x y => ?_⟩
    rw [hpow_sc, bivEval_scale, Finset.sum_eq_zero fun _ _ => by simp [bivEval], add_zero,
      ← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hm]
  have hR0_hopf : isHopfCoidealPoly p e D (bivScale ((p ^ e : ℕ) : ℤ) R0) :=
    ⟨bivDegLe_scale _ hR0, R0, fun _ => [], fun _ => [], hR0,
      fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩,
      fun F x y => by
        rw [bivEval_scale, Finset.sum_eq_zero fun _ _ => by simp [bivEval], add_zero]⟩
  have hR0_p : isHopfCoidealPoly p (e + 1) (p * D)
      (bivPow (bivScale ((p ^ e : ℕ) : ℤ) R0) p) := by
    have hpe : e + 1 ≤ e * p := by have := hp.two_le; nlinarith
    refine ⟨bivDegLe_pow (bivDegLe_scale _ hR0) p,
      bivScale ((p ^ (e * p - (e + 1)) : ℕ) : ℤ) (bivPow R0 p),
      fun _ => [], fun _ => [], bivDegLe_scale _ (bivDegLe_pow hR0 p),
      fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩, fun F x y => ?_⟩
    have hsc : ∀ k G a b, bivEval (bivPow (bivScale ((p ^ e : ℕ) : ℤ) R0) k) G a b =
        ((p ^ (e * k) : ℕ) : ℤ) * bivEval (bivPow R0 k) G a b := by
      intro k
      induction k with
      | zero => intro G a b; simp [bivPow, bivEval]
      | succ k ih =>
        intro G a b
        rw [bivPow, bivEval_mul, ih, bivPow, bivEval_mul]
        have hpull : ∀ H, bivEval H (fun u v => ((p ^ e : ℕ) : ℤ) * bivEval R0 G u v) a b =
            ((p ^ e : ℕ) : ℤ) * bivEval H (fun u v => bivEval R0 G u v) a b := by
          intro H; induction H with
          | nil => simp [bivEval]
          | cons s H ihH => rw [bivEval_cons, bivEval_cons, ihH]; ring
        simp only [bivEval_scale, hpull, Nat.mul_succ, pow_add, Nat.cast_mul]; ring
    rw [hsc, bivEval_scale, Finset.sum_eq_zero fun _ _ => by simp [bivEval], add_zero,
      ← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hpe]
  clear hsingle_scale
  have hpow_mul_comm : ∀ (A B : BivPoly) (k : ℕ) F x y,
      bivEval (bivPow (bivMul A B) k) F x y =
        bivEval (bivMul (bivPow A k) (bivPow B k)) F x y := by
    intro A B k
    induction k with
    | zero => intro F x y; simp only [bivPow, bivEval_mul]; simp [bivEval]
    | succ k ih =>
      intro F x y
      have hassoc : ∀ X Y Z G a b,
          bivEval (bivMul (bivMul X Y) Z) G a b = bivEval (bivMul X (bivMul Y Z)) G a b := by
        intro X Y Z G a b; simp [bivEval_mul]
      have hmid_eq : ∀ G a b, bivEval (bivMul (bivMul (bivPow B k) A) B) G a b =
          bivEval (bivMul A (bivPow B (k + 1))) G a b := fun G a b =>
        calc bivEval (bivMul (bivMul (bivPow B k) A) B) G a b
            = bivEval (bivMul B (bivMul (bivPow B k) A)) G a b := bivEval_mul_comm _ _ _ _ _
          _ = bivEval (bivMul B (bivMul A (bivPow B k))) G a b :=
                bivEval_congr_op (bivEval_mul_comm _ _) B G a b
          _ = bivEval (bivMul (bivMul A (bivPow B k)) B) G a b := bivEval_mul_comm _ _ _ _ _
          _ = bivEval (bivMul A (bivPow B (k + 1))) G a b := by rw [hassoc]; rfl
      calc bivEval (bivPow (bivMul A B) (k + 1)) F x y
          = bivEval (bivMul (bivMul (bivPow A k) (bivPow B k)) (bivMul A B)) F x y := by
              rw [bivPow, bivEval_mul, ih, ← bivEval_mul]
        _ = bivEval (bivMul (bivPow A k) (bivMul (bivMul (bivPow B k) A) B)) F x y := by
              rw [hassoc, bivEval_congr_op (fun G a b => (hassoc _ _ _ G a b).symm)]
        _ = bivEval (bivMul (bivPow A (k + 1)) (bivPow B (k + 1))) F x y := by
              rw [bivEval_congr_op hmid_eq, ← hassoc]; rfl
  have hpow_sc : ∀ (c : ℤ) (A : BivPoly) (k : ℕ) F x y,
      bivEval (bivPow (bivScale c A) k) F x y = c ^ k * bivEval (bivPow A k) F x y := by
    intro c A k
    induction k with
    | zero => intro F x y; simp [bivPow, bivEval]
    | succ k ih =>
      intro F x y
      rw [bivPow, bivEval_mul, ih, bivPow, bivEval_mul]
      have hpull : ∀ H, bivEval H (fun u v => c * bivEval A F u v) x y =
          c * bivEval H (fun u v => bivEval A F u v) x y := by
        intro H; induction H with
        | nil => simp [bivEval]
        | cons s H ihH => rw [bivEval_cons, bivEval_cons, ihH]; ring
      simp only [bivEval_scale, hpull, pow_succ]; ring
  have hgen_pair : ∀ d ∈ Finset.Icc 1 e,
      let tX := bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (P d) (deltaX p d))
      let tY := bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (Q d) (deltaY p d))
      isHopfCoidealPoly p e D tX ∧ isHopfCoidealPoly p (e + 1) (p * D) (bivPow tX p) ∧
        isHopfCoidealPoly p e D tY ∧ isHopfCoidealPoly p (e + 1) (p * D) (bivPow tY p) := by
    intro d hd
    have hde : d ≤ e := (Finset.mem_Icc.mp hd).2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hle_D : p ^ (d + 1) ≤ D := Nat.pow_le_pow_right hp.pos (by omega)
    have hdX_deg : bivDegLe (deltaX p d) (p ^ (d + 1)) := fun t ht => by
      simp only [deltaX, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl
      · simp
      · simpa using Nat.pow_le_pow_right hp.pos (by omega)
    have hdY_deg : bivDegLe (deltaY p d) (p ^ (d + 1)) := fun t ht => by
      simp only [deltaY, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl
      · simp
      · simpa using Nat.pow_le_pow_right hp.pos (by omega)
    have hPd := (hPQ d hd).1
    have hQd := (hPQ d hd).2
    have hdegX : bivDegLe (bivMul (P d) (deltaX p d)) D :=
      bivDegLe_mono (bivDegLe_mul hPd hdX_deg) (le_of_eq (Nat.sub_add_cancel hle_D))
    have hdegY : bivDegLe (bivMul (Q d) (deltaY p d)) D :=
      bivDegLe_mono (bivDegLe_mul hQd hdY_deg) (le_of_eq (Nat.sub_add_cancel hle_D))
    have htX : isHopfCoidealPoly p e D
        (bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (P d) (deltaX p d))) :=
      ⟨bivDegLe_scale _ hdegX, [], fun i => if i = d then P d else [], fun _ => [],
        by simp [bivDegLe], fun i _ => by
          by_cases h : i = d
          · subst h; exact ⟨by simpa using hPd, by simp [bivDegLe]⟩
          · simp [h, bivDegLe],
        fun F x y => by
          rw [bivEval_scale, bivEval_mul, Finset.sum_eq_single d]
          · simp only [↓reduceIte, bivEval_nil, mul_zero, zero_add, add_zero, bivEval_deltaX]
          · intro i _ h; simp [h, bivEval_nil]
          · intro hm; exact absurd hd hm⟩
    have htY : isHopfCoidealPoly p e D
        (bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (Q d) (deltaY p d))) :=
      ⟨bivDegLe_scale _ hdegY, [], fun _ => [], fun i => if i = d then Q d else [],
        by simp [bivDegLe], fun i _ => by
          by_cases h : i = d
          · subst h; exact ⟨by simp [bivDegLe], by simpa using hQd⟩
          · simp [h, bivDegLe],
        fun F x y => by
          rw [bivEval_scale, bivEval_mul, Finset.sum_eq_single d]
          · simp only [↓reduceIte, bivEval_nil, mul_zero, zero_add, bivEval_deltaY]
          · intro i _ h; simp [h, bivEval_nil]
          · intro hm; exact absurd hd hm⟩
    rcases eq_or_lt_of_le hde with hdeq | hlt
    · subst hdeq
      have hPX : isHopfCoidealPoly p (d + 1) (p * D)
          (bivPow (bivScale ((p ^ (d - d) : ℕ) : ℤ) (bivMul (P d) (deltaX p d))) p) := by
        have hP0 : bivDegLe (P d) 0 := by simpa [D] using hPd
        have hmul0 :=
          hopf_mul_left (le_refl (p ^ (d + 2))) (bivDegLe_pow hP0 p) (delta_pow_p hp he).1
        rw [Nat.mul_zero, zero_add, ← hpD] at hmul0
        exact hopf_congr (bivDegLe_pow htX.1 p) (fun F x y => by
          rw [hpow_sc, Nat.sub_self, pow_zero, Nat.cast_one, one_pow, one_mul, hpow_mul_comm]) hmul0
      have hQY : isHopfCoidealPoly p (d + 1) (p * D)
          (bivPow (bivScale ((p ^ (d - d) : ℕ) : ℤ) (bivMul (Q d) (deltaY p d))) p) := by
        have hQ0 : bivDegLe (Q d) 0 := by simpa [D] using hQd
        have hmul0 :=
          hopf_mul_left (le_refl (p ^ (d + 2))) (bivDegLe_pow hQ0 p) (delta_pow_p hp he).2
        rw [Nat.mul_zero, zero_add, ← hpD] at hmul0
        exact hopf_congr (bivDegLe_pow htY.1 p) (fun F x y => by
          rw [hpow_sc, Nat.sub_self, pow_zero, Nat.cast_one, one_pow, one_mul, hpow_mul_comm]) hmul0
      exact ⟨htX, hPX, htY, hQY⟩
    · have hexp : e + 1 - d ≤ (e - d) * p := by
        have h1 : 1 ≤ e - d := by omega
        have h2 : 2 ≤ p := hp.two_le
        calc e + 1 - d = (e - d) + 1 := by omega
          _ ≤ (e - d) * 2 := by omega
          _ ≤ (e - d) * p := Nat.mul_le_mul_left _ h2
      obtain ⟨r, hr⟩ : ∃ r, (e - d) * p = (e + 1 - d) + r := ⟨(e - d) * p - (e + 1 - d), by omega⟩
      have hp1 : 1 ≤ p := hp.pos
      obtain ⟨pm1, hpm1⟩ : ∃ pm1, p = pm1 + 1 := ⟨p - 1, by omega⟩
      have hHdegX : bivDegLe (bivScale ((p ^ r : ℕ) : ℤ)
          (bivMul (bivPow (bivMul (P d) (deltaX p d)) pm1) (P d))) (p * D - p ^ (d + 1)) := by
        refine bivDegLe_scale _ (bivDegLe_mono (bivDegLe_mul (bivDegLe_pow hdegX pm1) hPd) ?_)
        have : p * D = pm1 * D + D := by rw [hpm1, Nat.succ_mul]
        omega
      have hHdegY : bivDegLe (bivScale ((p ^ r : ℕ) : ℤ)
          (bivMul (bivPow (bivMul (Q d) (deltaY p d)) pm1) (Q d))) (p * D - p ^ (d + 1)) := by
        refine bivDegLe_scale _ (bivDegLe_mono (bivDegLe_mul (bivDegLe_pow hdegY pm1) hQd) ?_)
        have : p * D = pm1 * D + D := by rw [hpm1, Nat.succ_mul]
        omega
      set HX := bivScale ((p ^ r : ℕ) : ℤ) (bivMul (bivPow (bivMul (P d) (deltaX p d)) pm1) (P d))
      set HY := bivScale ((p ^ r : ℕ) : ℤ) (bivMul (bivPow (bivMul (Q d) (deltaY p d)) pm1) (Q d))
      have hd' : d ∈ Finset.Icc 1 (e + 1) := Finset.mem_Icc.mpr ⟨hd1, by omega⟩
      have hPX : isHopfCoidealPoly p (e + 1) (p * D)
          (bivPow (bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (P d) (deltaX p d))) p) := by
        refine ⟨bivDegLe_pow htX.1 p, [], fun i => if i = d then HX else [], fun _ => [],
          by simp [bivDegLe], fun i _ => by
            by_cases h : i = d
            · subst h; exact ⟨by simpa using hHdegX, by simp [bivDegLe]⟩
            · simp [h, bivDegLe],
          fun F x y => ?_⟩
        rw [hpow_sc, ← Nat.cast_pow, ← pow_mul, hr, pow_add, Nat.cast_mul,
          Finset.sum_eq_single d]
        · simp only [↓reduceIte, bivEval_nil, mul_zero, zero_add, add_zero]
          have hsplit_p : bivEval (bivPow (bivMul (P d) (deltaX p d)) p) F x y =
              bivEval (bivPow (bivMul (P d) (deltaX p d)) pm1)
                (fun a b => bivEval (bivMul (P d) (deltaX p d)) F a b) x y := by
            rw [hpm1, bivPow, bivEval_mul]
          rw [hsplit_p]
          simp only [HX, bivEval_scale, bivEval_mul, bivEval_deltaX]
          ring
        · intro i _ h; simp [h, bivEval]
        · intro hm; exact absurd hd' hm
      have hQY : isHopfCoidealPoly p (e + 1) (p * D)
          (bivPow (bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (Q d) (deltaY p d))) p) := by
        refine ⟨bivDegLe_pow htY.1 p, [], fun _ => [], fun i => if i = d then HY else [],
          by simp [bivDegLe], fun i _ => by
            by_cases h : i = d
            · subst h; exact ⟨by simp [bivDegLe], by simpa using hHdegY⟩
            · simp [h, bivDegLe],
          fun F x y => ?_⟩
        rw [hpow_sc, ← Nat.cast_pow, ← pow_mul, hr, pow_add, Nat.cast_mul,
          Finset.sum_eq_single d]
        · simp only [↓reduceIte, bivEval_nil, mul_zero, zero_add]
          have hsplit_p : bivEval (bivPow (bivMul (Q d) (deltaY p d)) p) F x y =
              bivEval (bivPow (bivMul (Q d) (deltaY p d)) pm1)
                (fun a b => bivEval (bivMul (Q d) (deltaY p d)) F a b) x y := by
            rw [hpm1, bivPow, bivEval_mul]
          rw [hsplit_p]
          simp only [HY, bivEval_scale, bivEval_mul, bivEval_deltaY]
          ring
        · intro i _ h; simp [h, bivEval]
        · intro hm; exact absurd hd' hm
      exact ⟨htX, hPX, htY, hQY⟩
  let terms : List BivPoly :=
    bivScale ((p ^ e : ℕ) : ℤ) R0 ::
      (List.range' 1 e).flatMap fun d =>
        [bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (P d) (deltaX p d)),
         bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (Q d) (deltaY p d))]
  have hterms : ∀ T ∈ terms,
      isHopfCoidealPoly p e D T ∧ isHopfCoidealPoly p (e + 1) (p * D) (bivPow T p) := by
    intro T hT
    simp only [terms, List.mem_cons, List.mem_flatMap, List.mem_range'] at hT
    rcases hT with rfl | ⟨d, hd, hTd⟩
    · exact ⟨hR0_hopf, hR0_p⟩
    · have gp := hgen_pair d (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [List.not_mem_nil, or_false] at hTd
      rcases hTd with rfl | rfl
      · exact ⟨gp.1, gp.2.1⟩
      · exact ⟨gp.2.2.1, gp.2.2.2⟩
  have hfold : ∀ L : List BivPoly,
      (∀ T ∈ L, isHopfCoidealPoly p e D T ∧ isHopfCoidealPoly p (e + 1) (p * D) (bivPow T p)) →
      isHopfCoidealPoly p e D L.flatten ∧
        isHopfCoidealPoly p (e + 1) (p * D) (bivPow L.flatten p) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨⟨by simp [bivDegLe], [], fun _ => [], fun _ => [], by simp [bivDegLe],
        fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩, fun _ _ _ => by simp [bivEval]⟩,
        ⟨bivDegLe_pow (by simp [bivDegLe]) p, [], fun _ => [], fun _ => [], by simp [bivDegLe],
        fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩, fun F x y => ?_⟩⟩
      obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      rw [ht, bivPow, bivEval_mul]
      simp [bivEval]
    | cons T L ih =>
      intro hL
      have hT := hL T List.mem_cons_self
      have hrest := ih fun S hS => hL S (List.mem_cons_of_mem T hS)
      exact ⟨hopf_add hT.1 hrest.1,
        hopf_pow_p_add hp (le_refl D) hT.1 hrest.1 hT.2 hrest.2⟩
  have hflat_res := (hfold terms hterms).2
  rw [hpD] at hflat_res
  have heq_U : ∀ F x y, bivEval U F x y = bivEval terms.flatten F x y := by
    intro F x y
    rw [heval]
    simp only [terms, List.flatten_cons, bivEval_append, bivEval_scale]
    congr 1
    have hfeq : Finset.Icc 1 e = ⟨↑(List.range' 1 e), List.nodup_range'⟩ := finset_Icc_eq_range' e
    rw [hfeq]
    change (List.map _ (List.range' 1 e)).sum = _
    generalize List.range' 1 e = S
    induction S with
    | nil => simp [bivEval]
    | cons d S ihS =>
      rw [List.map_cons, List.sum_cons]
      change _ + _ = bivEval (bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (P d) (deltaX p d)) ++
        (bivScale ((p ^ (e - d) : ℕ) : ℤ) (bivMul (Q d) (deltaY p d)) ++
          (S.flatMap fun i =>
            [bivScale ((p ^ (e - i) : ℕ) : ℤ) (bivMul (P i) (deltaX p i)),
             bivScale ((p ^ (e - i) : ℕ) : ℤ) (bivMul (Q i) (deltaY p i))]).flatten)) F x y
      rw [bivEval_append, bivEval_append, bivEval_scale, bivEval_scale, bivEval_mul, bivEval_mul,
        ← ihS]
      simp only [bivEval_deltaX, bivEval_deltaY]
      ring
  have hpow_eq : ∀ k F x y,
      bivEval (bivPow U k) F x y = bivEval (bivPow terms.flatten k) F x y := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro F x y
      rw [bivPow, bivEval_mul, ih, bivPow, bivEval_mul]
      generalize bivPow terms.flatten k = R
      induction R with
      | nil => rfl
      | cons s R ihR =>
        rw [bivEval_cons, bivEval_cons, heq_U, ihR]
  exact hopf_congr (hpD ▸ bivDegLe_pow hdU p) (hpow_eq p) hflat_res

private theorem hopf_coideal_master {p : ℕ} (hp : Nat.Prime p) :
    ∀ e : ℕ, 1 ≤ e →
      isHopfCoidealPoly p e (p ^ (e + 1))
        (bivPow bivXY (p ^ (e + 1)) ++ bivScale (-1) (bivPow bivXY (p ^ e))) := by
  intro e
  induction e with
  | zero => intro h; exact absurd h (by omega)
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      let R1 : BivPoly := (List.range' 1 (p - 1)).map fun k =>
        (((Nat.choose p k / p : ℕ) : ℤ), k, p - k)
      have hR1 : bivDegLe R1 p := by
        intro t ht
        rcases List.mem_map.mp ht with ⟨k, hk, rfl⟩
        rcases List.mem_range'.mp hk with ⟨_i, _hi, rfl⟩; dsimp only; omega
      have hR1_only : ∀ F x y, bivEval (bivPow bivXY p) F x y =
          F (x + p) y + F x (y + p) + (p : ℤ) * bivEval R1 F x y := by
        intro F x y
        rw [bivEval_pow_XY]
        have hdec : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          have := hp.two_le; omega
        rw [hdec, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; have := hp.two_le; omega)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
          Nat.sub_self, add_zero]
        have hmid : (p : ℤ) * ((List.range' 1 (p - 1)).map
            ((fun t : ℤ × ℕ × ℕ => t.1 * F (x + t.2.1) (y + t.2.2)) ∘
              fun k => (((Nat.choose p k / p : ℕ) : ℤ), k, p - k))).sum =
            ∑ k ∈ Finset.Icc 1 (p - 1), (Nat.choose p k : ℤ) * F (x + k) (y + (p - k)) := by
          have hfeq : Finset.Icc 1 (p - 1) = ⟨↑(List.range' 1 (p - 1)), List.nodup_range'⟩ :=
            finset_Icc_eq_range' (p - 1)
          have hlist : ∀ S : List ℕ, (∀ k ∈ S, k ∈ Finset.Icc 1 (p - 1)) →
              (p : ℤ) * (S.map fun k => ((Nat.choose p k / p : ℕ) : ℤ) *
                F (x + k) (y + (p - k))).sum =
              (S.map fun k => (Nat.choose p k : ℤ) * F (x + k) (y + (p - k))).sum := by
            intro S; induction S with
            | nil => intro _; simp
            | cons k S ihS =>
              intro hS
              have hk := Finset.mem_Icc.mp (hS k List.mem_cons_self)
              have hd := prime_dvd_choose (k := k) hp hk.1 (by have := hp.pos; omega)
              rw [List.map_cons, List.sum_cons, mul_add,
                ihS fun j hj => hS j (List.mem_cons_of_mem k hj), ← mul_assoc]
              congr 2
              exact_mod_cast Nat.mul_div_cancel' hd
          rw [hfeq]; exact hlist _ fun k hk => by
            rcases List.mem_range'.mp hk with ⟨i, hi, rfl⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hR1_ev : (p : ℤ) * bivEval R1 F x y =
            ∑ k ∈ Finset.Icc 1 (p - 1), (Nat.choose p k : ℤ) * F (x + k) (y + (p - k)) := by
          simpa only [R1, bivEval, List.map_map] using hmid
        rw [← hR1_ev]; ring
      let S1 : BivPoly := [(1, p, 0), (1, 0, p)]
      have hS1_p : ∀ F x y, bivEval (bivPow S1 p) F x y =
          F (x + p ^ 2) y + F x (y + p ^ 2) +
            (p : ℤ) * bivEval (R1.map fun t => (t.1, t.2.1 * p, t.2.2 * p)) F x y := by
        intro F x y
        have hscale : ∀ k G a b, bivEval (bivPow S1 k) G a b =
            bivEval (bivPow bivXY k) (fun u v => G (a + u * p) (b + v * p)) 0 0 := by
          intro k G a b
          change bivEval (bivPow ([(1, p, 0)] ++ [(1, 0, p)]) k) G a b = _
          rw [bivEval_pow_add, bivEval_pow_XY]
          have hpX : ∀ j H u v, bivEval (bivPow [(1, p, 0)] j) H u v = H (u + j * p) v := by
            intro j; induction j with
            | zero => intro _ _ _; simp [bivPow, bivEval]
            | succ j ihj =>
              intro H u v; rw [bivPow, bivEval_mul, ihj]
              simp only [bivEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, one_mul, Nat.succ_mul, Nat.add_assoc]
          have hpY : ∀ j H u v, bivEval (bivPow [(1, 0, p)] j) H u v = H u (v + j * p) := by
            intro j; induction j with
            | zero => intro _ _ _; simp [bivPow, bivEval]
            | succ j ihj =>
              intro H u v; rw [bivPow, bivEval_mul, ihj]
              simp only [bivEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, one_mul, Nat.succ_mul, Nat.add_assoc]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [bivEval_mul, hpX, hpY]; simp
        rw [hscale, hR1_only]
        simp only [zero_add, zero_mul, add_zero, sq, bivEval, List.map_map]
        rfl
      let R2 : BivPoly :=
        (R1.map fun t => (t.1, t.2.1 * p, t.2.2 * p)) ++
          bivScale (-1) R1 ++
          ((List.range' 1 p).flatMap fun j =>
            bivScale ((Nat.choose p j : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ))
              (bivMul (bivPow R1 j) (bivPow S1 (p - j))))
      have hR2 : bivDegLe R2 (p ^ 2) := by
        refine bivDegLe_append (bivDegLe_append ?_ ?_) ?_
        · intro t ht
          rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
          have := hR1 s hs; rw [sq]; nlinarith
        · exact bivDegLe_scale _ (bivDegLe_mono hR1 (by rw [sq]; exact Nat.le_mul_self p))
        · intro t ht
          rcases List.mem_flatMap.mp ht with ⟨j, hj, htj⟩
          have hjle : j ≤ p := by
            rcases List.mem_range'.mp hj with ⟨_ir, _hir, rfl⟩; omega
          have hS1d : bivDegLe S1 p := fun s hs => by
            simp only [S1, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> simp
          have hm := bivDegLe_scale ((Nat.choose p j : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ))
            (bivDegLe_mul (bivDegLe_pow hR1 j) (bivDegLe_pow hS1d (p - j)))
          refine le_trans (hm t htj) ?_
          rw [← add_mul, Nat.add_sub_of_le (by omega), sq]
      have hXYd : bivDegLe bivXY 1 := fun s hs => by
        simp only [bivXY, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp
      refine ⟨bivDegLe_append (by simpa using bivDegLe_pow hXYd (p ^ 2))
        (bivDegLe_scale _ (bivDegLe_mono (by simpa using bivDegLe_pow hXYd p)
          (by rw [sq]; exact Nat.le_mul_self p))),
        R2, fun _ => [(1, 0, 0)], fun _ => [(1, 0, 0)], hR2,
        fun _ _ => ⟨fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp,
          fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp⟩, fun F x y => ?_⟩
      have hpp : bivEval (bivPow bivXY (p ^ 2)) F x y =
          bivEval (bivPow (bivScale (p : ℤ) R1 ++ S1) p) F x y := by
        have hpmul : ∀ k G a b, bivEval (bivPow bivXY (p * k)) G a b =
            bivEval (bivPow (bivScale (p : ℤ) R1 ++ S1) k) G a b := by
          intro k
          induction k with
          | zero => intro G a b; simp [bivPow, bivEval]
          | succ k ihk =>
            intro G a b
            have hadd : ∀ m n H u v, bivEval (bivPow bivXY (m + n)) H u v =
                bivEval (bivPow bivXY m) (fun i j => bivEval (bivPow bivXY n) H i j) u v := by
              intro m n; induction n with
              | zero => intro H u v; simp [bivPow, bivEval]
              | succ n ihn =>
                intro H u v
                rw [← Nat.add_assoc, bivPow, bivEval_mul, ihn]
                simp [bivPow, bivEval_mul]
            rw [Nat.mul_succ, hadd, ihk, bivPow, bivEval_mul]
            have h1 : ∀ u v, bivEval (bivPow bivXY p) G u v =
                bivEval (bivScale (p : ℤ) R1 ++ S1) G u v := by
              intro u v
              rw [hR1_only, bivEval_append, bivEval_scale]
              simp only [S1, bivEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, one_mul]
              ring
            generalize bivPow (bivScale (p : ℤ) R1 ++ S1) k = W
            induction W with
            | nil => rfl
            | cons s W ihW =>
              rw [bivEval_cons, bivEval_cons, h1, ihW]
        rw [sq]; exact hpmul p F x y
      rw [bivEval_append, hpp, bivEval_pow_add, Finset.sum_range_succ' (n := p),
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have h0 : bivEval (bivMul (bivPow (bivScale (p : ℤ) R1) 0) (bivPow S1 p)) F x y =
          bivEval (bivPow S1 p) F x y := by simp only [bivPow, bivEval_mul]; simp [bivEval]
      have hscR : ∀ k G a b, bivEval (bivPow (bivScale (p : ℤ) R1) k) G a b =
          ((p ^ k : ℕ) : ℤ) * bivEval (bivPow R1 k) G a b := by
        intro k; induction k with
        | zero => intro G a b; simp [bivPow, bivEval]
        | succ k ihk =>
          intro G a b
          rw [bivPow, bivEval_mul, ihk, bivPow, bivEval_mul]
          have hp' : ∀ H, bivEval H (fun u v => (p : ℤ) * bivEval R1 G u v) a b =
              (p : ℤ) * bivEval H (fun u v => bivEval R1 G u v) a b := by
            intro H; induction H with
            | nil => simp [bivEval]
            | cons s H ihH => rw [bivEval_cons, bivEval_cons, ihH]; ring
          simp only [bivEval_scale, hp', pow_succ, Nat.cast_mul]; ring
      have htail : ∑ k ∈ Finset.range p, (Nat.choose p (k + 1) : ℤ) *
          bivEval (bivMul (bivPow (bivScale (p : ℤ) R1) (k + 1)) (bivPow S1 (p - (k + 1)))) F x y =
          (p : ℤ) * bivEval ((List.range' 1 p).flatMap fun j =>
            bivScale ((Nat.choose p j : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ))
              (bivMul (bivPow R1 j) (bivPow S1 (p - j)))) F x y := by
        have hlist : ∀ k : ℕ,
            (List.map (fun i => (Nat.choose p (i + 1) : ℤ) *
              bivEval (bivMul (bivPow (bivScale (p : ℤ) R1) (i + 1))
                (bivPow S1 (p - (i + 1)))) F x y) (List.range k)).sum =
            (p : ℤ) * bivEval ((List.range' 1 k).flatMap fun j =>
              bivScale ((Nat.choose p j : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ))
                (bivMul (bivPow R1 j) (bivPow S1 (p - j)))) F x y := by
          intro k; induction k with
          | zero => simp [bivEval]
          | succ k ihk =>
            rw [List.range_succ, List.range'_concat, List.map_append, List.sum_append,
              List.flatMap_append, bivEval_append, mul_add, ihk]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, bivEval_scale, one_mul,
              Nat.add_sub_cancel_left]
            rw [Nat.add_comm 1 k, bivEval_mul, hscR, ← bivEval_mul, pow_succ', Nat.cast_mul]
            ring
        exact hlist p
      have hIcc : Finset.Icc 1 1 = {1} := rfl
      rw [h0, hS1_p, htail, bivEval_scale, show p ^ 1 = p from pow_one p, hR1_only, hIcc,
        Finset.sum_singleton]
      simp only [R2, bivEval_append, bivEval_scale, pow_one, Nat.sub_self, pow_zero, Nat.cast_one,
        one_mul, bivEval_cons, bivEval_nil, add_zero]
      ring
    | succ k =>
      set e := k + 1
      have he : 1 ≤ e := Nat.succ_pos k
      set U := bivPow bivXY (p ^ (e + 1)) ++ bivScale (-1) (bivPow bivXY (p ^ e))
      have hU : isHopfCoidealPoly p e (p ^ (e + 1)) U := ih he
      have hUp : isHopfCoidealPoly p (e + 1) (p ^ (e + 2)) (bivPow U p) := hopf_pow_p hp he hU
      have hXYd : bivDegLe bivXY 1 := fun s hs => by
        simp only [bivXY, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp
      have hAdeg : bivDegLe (bivPow bivXY (p ^ e)) (p ^ (e + 1)) :=
        bivDegLe_mono (by simpa using bivDegLe_pow hXYd (p ^ e))
          (Nat.pow_le_pow_right hp.pos (by omega))
      have hmid : ∀ j ∈ Finset.Icc 1 (p - 1),
          isHopfCoidealPoly p (e + 1) (p ^ (e + 2))
            (bivScale (Nat.choose p j : ℤ)
              (bivMul (bivPow U j) (bivPow (bivPow bivXY (p ^ e)) (p - j)))) := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        rcases prime_dvd_choose hp hj'.1 (by have := hp.pos; omega) with ⟨q, hq⟩
        obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
        have hUj : isHopfCoidealPoly p e ((t + 1) * p ^ (e + 1)) (bivPow U (t + 1)) := by
          have : t * p ^ (e + 1) + p ^ (e + 1) = (t + 1) * p ^ (e + 1) := by ring
          rw [← this]; exact hopf_mul_left le_rfl (bivDegLe_pow hU.1 t) hU
        have hdeg : (p - (t + 1)) * p ^ (e + 1) + (t + 1) * p ^ (e + 1) = p ^ (e + 2) := by
          rw [← add_mul, Nat.sub_add_cancel (by have := hp.pos; omega), pow_succ' p (e + 1)]
        have hprod : isHopfCoidealPoly p e (p ^ (e + 2))
            (bivMul (bivPow (bivPow bivXY (p ^ e)) (p - (t + 1))) (bivPow U (t + 1))) := by
          rw [← hdeg]
          exact hopf_mul_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))
            (bivDegLe_pow hAdeg _) hUj
        have hsc := hopf_scale_p hprod
        have hqmul := hopf_mul_left (le_refl (p ^ (e + 2)))
          (D₁ := 0) (G := [(q, 0, 0)]) (fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs; simp) hsc
        rw [zero_add] at hqmul
        have hUAdeg : bivDegLe
            (bivMul (bivPow U (t + 1)) (bivPow (bivPow bivXY (p ^ e)) (p - (t + 1))))
            (p ^ (e + 2)) := by
          rw [← hdeg, Nat.add_comm ((p - (t + 1)) * p ^ (e + 1))]
          exact bivDegLe_mul hUj.1 (bivDegLe_pow hAdeg _)
        refine hopf_congr (bivDegLe_scale _ hUAdeg)
          (fun F x y => ?_) hqmul
        rw [bivEval_scale, bivEval_mul_comm, hq, Nat.cast_mul]
        rw [bivEval_mul (P := [(q, 0, 0)]), bivEval_cons, bivEval_nil, add_zero, add_zero,
          add_zero, bivEval_scale]
        ring
      let Lmid := List.range' 1 (p - 1)
      have hLmid : isHopfCoidealPoly p (e + 1) (p ^ (e + 2))
          (Lmid.flatMap fun j => bivScale (Nat.choose p j : ℤ)
            (bivMul (bivPow U j) (bivPow (bivPow bivXY (p ^ e)) (p - j)))) := by
        have hrec : ∀ S : List ℕ, (∀ j ∈ S, j ∈ Finset.Icc 1 (p - 1)) →
            isHopfCoidealPoly p (e + 1) (p ^ (e + 2))
              (S.flatMap fun j => bivScale (Nat.choose p j : ℤ)
                (bivMul (bivPow U j) (bivPow (bivPow bivXY (p ^ e)) (p - j)))) := by
          intro S; induction S with
          | nil =>
            intro _
            exact ⟨by simp [bivDegLe], [], fun _ => [], fun _ => [], by simp [bivDegLe],
              fun _ _ => ⟨by simp [bivDegLe], by simp [bivDegLe]⟩, fun _ _ _ => by simp [bivEval]⟩
          | cons j S ihS =>
            intro hS
            exact hopf_add (hmid j (hS j List.mem_cons_self))
              (ihS fun i hi => hS i (List.mem_cons_of_mem j hi))
        exact hrec Lmid fun j hj => by
          rcases List.mem_range'.mp hj with ⟨i, hi, rfl⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpow_pow : ∀ a b F x y,
          bivEval (bivPow (bivPow bivXY a) b) F x y = bivEval (bivPow bivXY (a * b)) F x y := by
        intro a b; induction b with
        | zero => intro _ _ _; simp [bivPow]
        | succ b ihb =>
          intro F x y
          rw [bivPow, bivEval_mul, ihb, Nat.mul_succ]
          have hadd : ∀ (k m : ℕ) (G : ℕ → ℕ → ℤ) (u v : ℕ),
              bivEval (bivPow bivXY m) (fun r s => bivEval (bivPow bivXY k) G r s) u v =
                bivEval (bivPow bivXY (m + k)) G u v := by
            intro k; induction k with
            | zero => intro m G u v; simp [bivPow, bivEval_cons, bivEval_nil]
            | succ k ihk =>
              intro m G u v
              simp only [bivPow, bivEval_mul]
              exact ihk m (fun r s => bivEval bivXY G r s) u v
          exact hadd a (a * b) F x y
      refine hopf_congr
        (bivDegLe_append (by simpa using bivDegLe_pow hXYd (p ^ (e + 2)))
          (bivDegLe_scale _ (bivDegLe_mono (by simpa using bivDegLe_pow hXYd (p ^ (e + 1)))
            (Nat.pow_le_pow_right hp.pos (by omega)))))
        (fun F x y => ?_) (hopf_add hUp hLmid)
      have heq_base : ∀ G a b, bivEval (bivPow bivXY (p ^ (e + 1))) G a b =
          bivEval (U ++ bivPow bivXY (p ^ e)) G a b := by
        intro G a b; simp [U, bivEval_append, bivEval_scale]
      have hpe2 : bivEval (bivPow bivXY (p ^ (e + 2))) F x y =
          bivEval (bivPow (U ++ bivPow bivXY (p ^ e)) p) F x y := by
        rw [pow_succ, ← hpow_pow]
        have hstep : ∀ k G a b, bivEval (bivPow (bivPow bivXY (p ^ (e + 1))) k) G a b =
            bivEval (bivPow (U ++ bivPow bivXY (p ^ e)) k) G a b := by
          intro k; induction k with
          | zero => intro _ _ _; rfl
          | succ k ihk =>
            intro G a b; rw [bivPow, bivEval_mul, ihk, bivPow, bivEval_mul]
            generalize bivPow (U ++ bivPow bivXY (p ^ e)) k = W
            induction W with
            | nil => rfl
            | cons s W ihW =>
              rw [bivEval_cons, bivEval_cons, heq_base, ihW]
        exact hstep p F x y
      rw [bivEval_append, bivEval_scale, hpe2, bivEval_pow_add]
      have hdec : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        have := hp.two_le; omega
      rw [hdec, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; have := hp.two_le; omega)]
      have h0 : (Nat.choose p 0 : ℤ) *
          bivEval (bivMul (bivPow U 0) (bivPow (bivPow bivXY (p ^ e)) (p - 0))) F x y =
          bivEval (bivPow bivXY (p ^ (e + 1))) F x y := by
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, bivPow,
          bivEval_mul, hpow_pow, ← pow_succ]
        simp [bivEval]
      have hpt : (Nat.choose p p : ℤ) *
          bivEval (bivMul (bivPow U p) (bivPow (bivPow bivXY (p ^ e)) (p - p))) F x y =
          bivEval (bivPow U p) F x y := by
        rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, bivEval_mul_comm]
        simp only [bivPow, bivEval_mul]; simp [bivEval]
      have hfl : bivEval (Lmid.flatMap fun j => bivScale (Nat.choose p j : ℤ)
          (bivMul (bivPow U j) (bivPow (bivPow bivXY (p ^ e)) (p - j)))) F x y =
          ∑ j ∈ Finset.Icc 1 (p - 1), (Nat.choose p j : ℤ) *
            bivEval (bivMul (bivPow U j) (bivPow (bivPow bivXY (p ^ e)) (p - j))) F x y := by
        rw [finset_Icc_eq_range' (p - 1)]
        change bivEval (Lmid.flatMap _) F x y = (Lmid.map _).sum
        dsimp only [Lmid]
        generalize List.range' 1 (p - 1) = S
        induction S with
        | nil => simp [bivEval]
        | cons j S ihS => simp [bivEval_append, bivEval_scale, ihS]
      rw [h0, hpt, bivEval_append, hfl]; ring

/-- Degree-bounded graded `p`-adic binomial Hopf coideal congruence: for every prime `p`, every
`e >= 1`, every `n >= p^e`, and every bivariate kernel `F : Nat -> Nat -> Int` satisfying the causal
graded `p^d`-periodicity conditions in both coordinates below total index `n + p^e * (p - 1)`,
`sum_{k = 0}^{n + T_e} C(n + T_e, k) F(k, n + T_e - k) = sum_{k = 0}^n C(n, k) F(k, n - k)`
modulo `p^e`, where `T_e = p^e * (p - 1)`. -/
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
  set r := n - p ^ e
  have hn_eq : n = r + p ^ e := by omega
  have hTe : p ^ e + p ^ e * (p - 1) = p ^ (e + 1) := by
    rw [pow_succ, Nat.mul_sub_one,
      Nat.add_sub_cancel' (by simpa using Nat.mul_le_mul_left (p ^ _) hp.pos)]
  have hN_eq : n + p ^ e * (p - 1) = r + p ^ (e + 1) := by omega
  have hXYd : bivDegLe bivXY 1 := fun s hs => by
    simp only [bivXY, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp
  have hshift := hopf_mul_left (le_refl (p ^ (e + 1)))
    (by simpa using bivDegLe_pow hXYd r) (hopf_coideal_master hp e he)
  obtain ⟨_, R0, P, Q, _, hPQ, heval⟩ := hshift
  have hadd_xy : ∀ u v : ℕ, bivEval (bivMul (bivPow bivXY u) (bivPow bivXY v)) F 0 0 =
      bivEval (bivPow bivXY (u + v)) F 0 0 := by
    intro u v; induction v with
    | zero => simp only [bivPow, bivEval_mul]; simp [bivEval]
    | succ v ih =>
      have hih : ∀ G : ℕ → ℕ → ℤ, bivEval (bivPow bivXY u)
          (fun a b => bivEval (bivPow bivXY v) G a b) 0 0 =
          bivEval (bivPow bivXY (u + v)) G 0 0 := by
        clear ih
        induction v with
        | zero => intro G; simp [bivPow, bivEval_cons, bivEval_nil]
        | succ w ihw =>
          intro G
          simp only [bivPow, bivEval_mul]
          exact ihw (fun a b => bivEval bivXY G a b)
      rw [bivEval_mul]
      simp only [bivPow, bivEval_mul]
      exact hih (fun a b => bivEval bivXY F a b)
  have hlhs : bivEval (bivMul (bivPow bivXY r)
      (bivPow bivXY (p ^ (e + 1)) ++ bivScale (-1) (bivPow bivXY (p ^ e)))) F 0 0 =
      (∑ k ∈ Finset.range (n + p ^ e * (p - 1) + 1),
        (Nat.choose (n + p ^ e * (p - 1)) k : ℤ) * F k (n + p ^ e * (p - 1) - k)) -
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * F k (n - k) := by
    have hdist : bivEval (bivMul (bivPow bivXY r)
        (bivPow bivXY (p ^ (e + 1)) ++ bivScale (-1) (bivPow bivXY (p ^ e)))) F 0 0 =
        bivEval (bivMul (bivPow bivXY r) (bivPow bivXY (p ^ (e + 1)))) F 0 0 -
          bivEval (bivMul (bivPow bivXY r) (bivPow bivXY (p ^ e))) F 0 0 := by
      simp only [bivEval_mul, bivEval_append, bivEval_scale]
      generalize bivPow bivXY r = W
      induction W with
      | nil => simp [bivEval]
      | cons s W ihW =>
        rw [bivEval_cons, bivEval_cons, bivEval_cons, ihW]; ring
    rw [hdist, hadd_xy, hadd_xy, ← hN_eq, ← hn_eq, bivEval_pow_XY, bivEval_pow_XY]
    simp
  rw [← hlhs, heval]
  refine dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun d hd => ?_)
  have hde : d ≤ e := (Finset.mem_Icc.mp hd).2
  have hsplit : ((p ^ e : ℕ) : ℤ) = ((p ^ (e - d) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hde]
  rw [hsplit]
  refine mul_dvd_mul_left _ (dvd_add ?_ ?_)
  · have hPd := (hPQ d hd).1
    rw [← hN_eq] at hPd
    unfold bivEval
    have hdvd_list : ∀ L : BivPoly, bivDegLe L (n + p ^ e * (p - 1) - p ^ (d + 1)) →
        ((p ^ d : ℕ) : ℤ) ∣
          (L.map fun t => t.1 * (F (t.2.1 + p ^ (d + 1)) t.2.2 - F (t.2.1 + p ^ d) t.2.2)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons t L ihL =>
        intro hL
        simp only [List.map_cons, List.sum_cons]
        exact dvd_add (dvd_mul_of_dvd_right (hX d hd t.2.1 t.2.2 (hL t List.mem_cons_self)) _)
          (ihL fun s hs => hL s (List.mem_cons_of_mem t hs))
    simpa using hdvd_list (P d) hPd
  · have hQd := (hPQ d hd).2
    rw [← hN_eq] at hQd
    have hdvd_list : ∀ L : BivPoly, bivDegLe L (n + p ^ e * (p - 1) - p ^ (d + 1)) →
        ((p ^ d : ℕ) : ℤ) ∣
          (L.map fun t => t.1 * (F t.2.1 (t.2.2 + p ^ (d + 1)) - F t.2.1 (t.2.2 + p ^ d))).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons t L ihL =>
        intro hL
        simp only [List.map_cons, List.sum_cons]
        exact dvd_add (dvd_mul_of_dvd_right (hY d hd t.2.1 t.2.2 (hL t List.mem_cons_self)) _)
          (ihL fun s hs => hL s (List.mem_cons_of_mem t hs))
    simpa [bivEval] using hdvd_list (Q d) hQd

/-- Predicate for membership in the graded `p`-adic Hurwitz periodicity filtration `K_p`:
for every `e >= 1` and `n >= p^e`, `f(n + p^e * (p - 1)) = f(n) (mod p^e)`. -/
def InPadicHurwitzFiltration (p : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ e n : ℕ, 1 ≤ e → p ^ e ≤ n → ((p ^ e : ℕ) : ℤ) ∣ (f (n + p ^ e * (p - 1)) - f n)

private def inCausalFiltration (p N : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ e n : ℕ, 1 ≤ e → p ^ e ≤ n → n + p ^ e * (p - 1) ≤ N →
    ((p ^ e : ℕ) : ℤ) ∣ (f (n + p ^ e * (p - 1)) - f n)

private theorem causal_mul {p N : ℕ} (hp : Nat.Prime p) {f g : ℕ → ℤ}
    (hf : inCausalFiltration p N f) (hg : inCausalFiltration p N g) :
    inCausalFiltration p N (hurwitzMul f g) := by
  intro e n he hn hN
  have hTd : ∀ d, 1 ≤ d → p ^ d + p ^ d * (p - 1) = p ^ (d + 1) := fun d _ => by
    rw [pow_succ, Nat.mul_sub_one,
      Nat.add_sub_cancel' (by simpa using Nat.mul_le_mul_left (p ^ _) hp.pos)]
  simp only [hurwitzMul, mul_assoc]
  refine binomial_hopf_coideal_congruence hp he hn (fun a b => f a * g b) ?_ ?_
  · intro d hd a b hab
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have htop : p ^ (d + 1) ≤ n + p ^ e * (p - 1) := by
      have hpd : p ^ (d + 1) ≤ p ^ (e + 1) :=
        Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ (Finset.mem_Icc.mp hd).2)
      have hTe := hTd e he; omega
    rw [← sub_mul, ← hTd d hd1, ← Nat.add_assoc]
    exact dvd_mul_of_dvd_left (hf d (a + p ^ d) hd1 (Nat.le_add_left _ _) (by
      rw [Nat.add_assoc, hTd d hd1]; omega)) _
  · intro d hd a b hab
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have htop : p ^ (d + 1) ≤ n + p ^ e * (p - 1) := by
      have hpd : p ^ (d + 1) ≤ p ^ (e + 1) :=
        Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ (Finset.mem_Icc.mp hd).2)
      have hTe := hTd e he; omega
    rw [← mul_sub, ← hTd d hd1, ← Nat.add_assoc]
    exact dvd_mul_of_dvd_right (hg d (b + p ^ d) hd1 (Nat.le_add_left _ _) (by
      rw [Nat.add_assoc, hTd d hd1]; omega)) _

private theorem causal_one (p N : ℕ) (hp : Nat.Prime p) : inCausalFiltration p N hurwitzOne := by
  intro e n he hn _
  have h1 : 1 ≤ n := le_trans (Nat.one_le_pow e p hp.pos) hn
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, s + 1 + p ^ e * (p - 1) = t + 1 := ⟨s + p ^ e * (p - 1), by omega⟩
  simp [ht, hurwitzOne]

private theorem causal_add {p N : ℕ} {f g : ℕ → ℤ}
    (hf : inCausalFiltration p N f) (hg : inCausalFiltration p N g) :
    inCausalFiltration p N (hurwitzAdd f g) := by
  intro e n he hn hN
  have : hurwitzAdd f g (n + p ^ e * (p - 1)) - hurwitzAdd f g n =
      (f (n + p ^ e * (p - 1)) - f n) + (g (n + p ^ e * (p - 1)) - g n) := by
    simp only [hurwitzAdd]; ring
  rw [this]; exact dvd_add (hf e n he hn hN) (hg e n he hn hN)

private theorem causal_smul {p N : ℕ} (c : ℤ) {f : ℕ → ℤ}
    (hf : inCausalFiltration p N f) : inCausalFiltration p N (hurwitzSmul c f) := by
  intro e n he hn hN
  simp only [hurwitzSmul, ← mul_sub]
  exact dvd_mul_of_dvd_right (hf e n he hn hN) c

private theorem causal_pow {p N : ℕ} (hp : Nat.Prime p) {f : ℕ → ℤ}
    (hf : inCausalFiltration p N f) (k : ℕ) : inCausalFiltration p N (hurwitzPow f k) := by
  induction k with
  | zero => exact causal_one p N hp
  | succ k ih => exact causal_mul hp ih hf

private theorem prime_pow_dvd_factorial_of_ge {p e m : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hm : p ^ e ≤ m) : p ^ e ∣ Nat.factorial m := by
  have hpow_ge : ∀ k : ℕ, k + 1 ≤ p ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ]
      have h1 : 1 ≤ p ^ k := Nat.pow_pos hp.pos
      calc k + 1 + 1 ≤ p ^ k + p ^ k := by omega
        _ = p ^ k * 2 := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp.two_le
  have he_le : e ≤ p ^ (e - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simpa using hpow_ge k
  have hmul : ∀ t : ℕ, p ^ t ∣ Nat.factorial (t * p) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      have hle : t * p < (t + 1) * p := by have := hp.pos; nlinarith
      have hstep : Nat.factorial ((t + 1) * p) =
          (t + 1) * p * Nat.factorial ((t + 1) * p - 1) := by
        have hpos : 1 ≤ (t + 1) * p := Nat.mul_pos (Nat.succ_pos t) hp.pos
        conv_lhs => rw [show (t + 1) * p = ((t + 1) * p - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hpos, mul_assoc]
      rw [hstep, pow_succ']
      exact mul_dvd_mul (dvd_mul_left p (t + 1))
        (dvd_trans ih (Nat.factorial_dvd_factorial (by omega)))
  refine dvd_trans (hmul e) (Nat.factorial_dvd_factorial ?_)
  calc e * p ≤ p ^ (e - 1) * p := Nat.mul_le_mul_right p he_le
    _ = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
    _ ≤ m := hm

private theorem causal_poly {p : ℕ} (hp : Nat.Prime p) (N : ℕ) (P : List ℤ) :
    inCausalFiltration p N (polyHurwitz P) := by
  intro e n he hn _
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos hp.pos) hn).ne'
  have hN0 : n + p ^ e * (p - 1) ≠ 0 := by omega
  simp only [polyHurwitz, hn0, hN0, ↓reduceIte]
  exact dvd_sub
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (prime_pow_dvd_factorial_of_ge hp he (by omega))) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (prime_pow_dvd_factorial_of_ge hp he hn)) _)

/-- The graded `p`-adic Hurwitz periodicity filtration `InPadicHurwitzFiltration p` is a unital
subring of `(Int[[[[x]]]], +, hurwitzMul)` containing every ordinary integer polynomial
`polyHurwitz P`. -/
theorem hurwitz_padic_filtration_subring {p : ℕ} (hp : Nat.Prime p) :
    InPadicHurwitzFiltration p hurwitzOne ∧
      (∀ P : List ℤ, InPadicHurwitzFiltration p (polyHurwitz P)) ∧
      (∀ f g : ℕ → ℤ, InPadicHurwitzFiltration p f → InPadicHurwitzFiltration p g →
        InPadicHurwitzFiltration p (hurwitzAdd f g) ∧
          InPadicHurwitzFiltration p (hurwitzMul f g)) := by
  refine ⟨fun e n he hn => causal_one p (n + p ^ e * (p - 1)) hp e n he hn le_rfl,
    fun P e n he hn => causal_poly hp (n + p ^ e * (p - 1)) P e n he hn le_rfl,
    fun f g hf hg => ⟨fun e n he hn =>
      causal_add (fun d m hd hm _ => hf d m hd hm) (fun d m hd hm _ => hg d m hd hm)
        e n he hn le_rfl,
      fun e n he hn =>
      causal_mul hp (fun d m hd hm _ => hf d m hd hm) (fun d m hd hm _ => hg d m hd hm)
        e n he hn le_rfl⟩⟩

/-- Universal prime-power periodicity of the generalized Hanna family: for every `c : Nat`, `u :
Int`,
`P : List Int`, every prime `p`, every exponent `e >= 1`, and every integer `n >= p^e`, both
`genHannaSeq c u P` and `genHannaLog c u P` are periodic modulo `p^e` with period
`p^e * (p - 1)`. -/
theorem genHanna_prime_pow_periodic (c : ℕ) (u : ℤ) (P : List ℤ) {p : ℕ} (hp : Nat.Prime p) :
    InPadicHurwitzFiltration p (genHannaSeq c u P) ∧
      InPadicHurwitzFiltration p (genHannaLog c u P) := by
  have hTd : ∀ d, 1 ≤ d → p ^ d + p ^ d * (p - 1) = p ^ (d + 1) := fun d _ => by
    rw [pow_succ, Nat.mul_sub_one,
      Nat.add_sub_cancel' (by simpa using Nat.mul_le_mul_left (p ^ _) hp.pos)]
  have hcausal : ∀ N : ℕ,
      inCausalFiltration p N (genHannaSeq c u P) ∧ inCausalFiltration p N (genHannaLog c u P) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun e n he hn hN => by have : 1 ≤ p ^ e := Nat.pow_pos hp.pos; omega,
        fun e n he hn hN => by have : 1 ≤ p ^ e := Nat.pow_pos hp.pos; omega⟩
    | succ M ih =>
      have ha_step : inCausalFiltration p (M + 1) (genHannaSeq c u P) := by
        intro e n he hn hN
        rcases lt_or_eq_of_le hN with hlt | heq
        · exact ih.1 e n he hn (Nat.lt_succ_iff.mp hlt)
        · rw [genHannaSeq_rec, genHannaSeq_rec]
          have hswap : ∀ m, ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℤ) * genHannaBranch c u P k (m - k) =
              ∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℤ) * genHannaBranch c u P (m - k) k := by
            intro m
            rw [← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hle, Nat.choose_symm hle]
          rw [hswap, hswap]
          refine binomial_hopf_coideal_congruence hp he hn
            (fun a b => genHannaBranch c u P b a) ?_ ?_
          · intro d hd a b hab
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            cases b with
            | zero =>
              have h1 : 0 < a + p ^ (d + 1) :=
                lt_of_lt_of_le (Nat.pow_pos hp.pos) (Nat.le_add_left _ _)
              have h2 : 0 < a + p ^ d := lt_of_lt_of_le (Nat.pow_pos hp.pos) (Nat.le_add_left _ _)
              obtain ⟨s1, hs1⟩ : ∃ s1, a + p ^ (d + 1) = s1 + 1 := ⟨a + p ^ (d + 1) - 1, by omega⟩
              obtain ⟨s2, hs2⟩ : ∃ s2, a + p ^ d = s2 + 1 := ⟨a + p ^ d - 1, by omega⟩
              simp [hs1, hs2, genHannaBranch, hurwitzPow, hurwitzOne]
            | succ b' =>
              have hbr : inCausalFiltration p M (genHannaBranch c u P (b' + 1)) :=
                causal_pow hp (causal_add (causal_add (causal_pow hp ih.1 _) (causal_smul u ih.2))
                  (causal_poly hp M P)) (b' + 1)
              rw [← hTd d hd1, ← Nat.add_assoc]
              refine hbr d (a + p ^ d) hd1 (Nat.le_add_left _ _) ?_
              rw [Nat.add_assoc, hTd d hd1]; omega
          · intro d hd a b _
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [← hTd d hd1, ← Nat.add_assoc, mul_comm (p ^ d) (p - 1)]
            exact genHannaBranch_period_index c u P hp d (b + p ^ d) (p - 1) a
      refine ⟨ha_step, fun e n he hn hN => ?_⟩
      rcases lt_or_eq_of_le hN with hlt | heq
      · exact ih.2 e n he hn (Nat.lt_succ_iff.mp hlt)
      · rcases eq_or_lt_of_le hn with rfl | hgt
        · have hgauss := (genHanna_self_modulus_congruences c u P).2
          have hd1 : ((p ^ e : ℕ) : ℤ) ∣ genHannaLog c u P (p ^ e) :=
            hgauss (p ^ e) (Nat.one_le_pow e p hp.pos)
          have hd2 : ((p ^ e : ℕ) : ℤ) ∣ genHannaLog c u P (p ^ e + p ^ e * (p - 1)) := by
            rw [hTd e he]
            exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega)))
              (hgauss (p ^ (e + 1)) (Nat.one_le_pow _ p hp.pos))
          exact dvd_sub hd2 hd1
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hme : p ^ e ≤ m := by omega
          have hderiv : inCausalFiltration p M (hurwitzDeriv (genHannaSeq c u P)) :=
            fun d j hd hj hM => by
              unfold hurwitzDeriv
              rw [show j + p ^ d * (p - 1) + 1 = j + 1 + p ^ d * (p - 1) by omega]
              exact ha_step d (j + 1) hd (by omega) (by omega)
          have hinv : inCausalFiltration p M (hurwitzInv (genHannaSeq c u P)) := by
            intro d j hd hj hM
            have hcong := (hurwitzPow_prime_pow_cong_one _ (genHannaSeq_zero c u P) hp).2 d
            have hpd := causal_pow hp ih.1 (p ^ d - 1) d j hd hj hM
            have hd1 := hcong (j + p ^ d * (p - 1)) hd
            have hd2 := hcong j hd
            have hrew : hurwitzInv (genHannaSeq c u P) (j + p ^ d * (p - 1)) -
                hurwitzInv (genHannaSeq c u P) j =
                (hurwitzInv (genHannaSeq c u P) (j + p ^ d * (p - 1)) -
                  hurwitzPow (genHannaSeq c u P) (p ^ d - 1) (j + p ^ d * (p - 1))) +
                (hurwitzPow (genHannaSeq c u P) (p ^ d - 1) (j + p ^ d * (p - 1)) -
                  hurwitzPow (genHannaSeq c u P) (p ^ d - 1) j) -
                (hurwitzInv (genHannaSeq c u P) j -
                  hurwitzPow (genHannaSeq c u P) (p ^ d - 1) j) := by ring
            rw [hrew]; exact dvd_sub (dvd_add hd1 hpd) hd2
          have hres := causal_mul hp hderiv hinv e m he hme (by omega)
          simpa [genHannaLog, hurwitzLog, Nat.succ_add] using hres
  exact ⟨fun e n he hn => (hcausal (n + p ^ e * (p - 1))).1 e n he hn le_rfl,
    fun e n he hn => (hcausal (n + p ^ e * (p - 1))).2 e n he hn le_rfl⟩

/-- Exact `p`-primary factor `p^(v_p(M))` of a positive integer `M` (for prime `p`). -/
def primePowPart (p M : ℕ) : ℕ :=
  p ^ ((Finset.range (M + 1)).filter fun e => p ^ e ∣ M).sup id

/-- Universal modulus period `lcm_{p^e || M} (p^e * (p - 1))` for `M >= 1`. -/
def universalPeriod (M : ℕ) : ℕ :=
  ((Finset.Icc 2 M).filter fun p => Nat.Prime p ∧ p ∣ M).lcm
    fun p => primePowPart p M * (p - 1)

/-- Universal preperiod threshold `max_{p^e || M} p^e` (`<= M` for every `M >= 1`). -/
def universalThreshold (M : ℕ) : ℕ :=
  ((Finset.Icc 2 M).filter fun p => Nat.Prime p ∧ p ∣ M).sup
    fun p => primePowPart p M

private theorem primePowPart_spec {p M : ℕ} (hp : Nat.Prime p) (hM : 1 ≤ M) :
    (∃ e : ℕ, primePowPart p M = p ^ e ∧ p ^ e ∣ M ∧ ¬ p ^ (e + 1) ∣ M ∧
      (p ∣ M → 1 ≤ e)) := by
  have hpow_gt : ∀ k : ℕ, k < p ^ k := fun k => Nat.lt_pow_self hp.one_lt
  set S := (Finset.range (M + 1)).filter fun e => p ^ e ∣ M
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), by simp⟩
  set e := S.sup id
  have he_mem : e ∈ S := by
    obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
    change S.sup id ∈ S; rw [hsup]; exact hb
  have hdvd : p ^ e ∣ M := (Finset.mem_filter.mp he_mem).2
  have hndvd : ¬ p ^ (e + 1) ∣ M := by
    intro hd
    have hleM : e + 1 ≤ M := le_trans (le_of_lt (hpow_gt (e + 1))) (Nat.le_of_dvd hM hd)
    have hmem : e + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd⟩
    have hle : e + 1 ≤ e := Finset.le_sup (f := id) hmem
    omega
  refine ⟨e, rfl, hdvd, hndvd, fun hpM => ?_⟩
  have h1 : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa using hpM⟩
  exact Finset.le_sup (f := id) h1

/-- Universal all-modulus eventual periodicity theorem across the entire three-parameter Hanna
family: for every `c : Nat`, `u : Int`, `P : List Int`, and every positive integer `M >= 1`, we have
`1 <= universalPeriod M`, `universalThreshold M <= M`, and for every `n >= universalThreshold M`
(in particular every `n >= M`), both `genHannaSeq c u P` and `genHannaLog c u P` repeat modulo `M`
with period `universalPeriod M`. -/
theorem genHanna_all_moduli_periodic (c : ℕ) (u : ℤ) (P : List ℤ) (M : ℕ) (hM : 1 ≤ M) :
    1 ≤ universalPeriod M ∧
      universalThreshold M ≤ M ∧
      (∀ n : ℕ, universalThreshold M ≤ n →
        (M : ℤ) ∣ (genHannaSeq c u P (n + universalPeriod M) - genHannaSeq c u P n) ∧
        (M : ℤ) ∣ (genHannaLog c u P (n + universalPeriod M) - genHannaLog c u P n)) := by
  have hper_pos : 1 ≤ universalPeriod M := by
    unfold universalPeriod
    refine Nat.one_le_iff_ne_zero.mpr ?_
    intro hz
    rw [Finset.lcm_eq_zero_iff] at hz
    obtain ⟨p, hp, h0⟩ := hz
    obtain ⟨_, hp', _⟩ := Finset.mem_filter.mp hp
    have h1 : 0 < primePowPart p M := Nat.pow_pos hp'.pos
    have h2 : 0 < p - 1 := by have := hp'.two_le; omega
    exact (Nat.mul_pos h1 h2).ne' h0
  have hth_le : universalThreshold M ≤ M := by
    unfold universalThreshold
    refine Finset.sup_le fun p hp => ?_
    obtain ⟨_, hp', _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, heq, hdvd, _, _⟩ := primePowPart_spec hp' hM
    rw [heq]; exact Nat.le_of_dvd hM hdvd
  have hshift : ∀ {f : ℕ → ℤ} {p e : ℕ}, Nat.Prime p → 1 ≤ e → InPadicHurwitzFiltration p f →
      ∀ k n : ℕ, p ^ e ≤ n → ((p ^ e : ℕ) : ℤ) ∣ (f (n + k * (p ^ e * (p - 1))) - f n) := by
    intro f p e hp he hf k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      have hstep := hf e (n + k * (p ^ e * (p - 1))) he (by omega)
      have hprev := ih n hn
      have hrew : f (n + (k + 1) * (p ^ e * (p - 1))) - f n =
          (f (n + k * (p ^ e * (p - 1)) + p ^ e * (p - 1)) - f (n + k * (p ^ e * (p - 1)))) +
            (f (n + k * (p ^ e * (p - 1))) - f n) := by
        rw [show n + (k + 1) * (p ^ e * (p - 1)) =
          n + k * (p ^ e * (p - 1)) + p ^ e * (p - 1) by ring]; ring
      rw [hrew]; exact dvd_add hstep hprev
  refine ⟨hper_pos, hth_le, fun n hn => ?_⟩
  have hfor : ∀ f : ℕ → ℤ, (∀ p : ℕ, Nat.Prime p → InPadicHurwitzFiltration p f) →
      (M : ℤ) ∣ (f (n + universalPeriod M) - f n) := by
    intro f hf
    refine nat_dvd_of_prime_pow_dvd hM fun p d hp hpd => ?_
    cases d with
    | zero => simp
    | succ d' =>
      have hpM : p ∣ M := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero d')) hpd
      have hpmem : p ∈ (Finset.Icc 2 M).filter (fun q => Nat.Prime q ∧ q ∣ M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_of_dvd hM hpM⟩, hp, hpM⟩
      obtain ⟨e, heq, _, hndvd, he1⟩ := primePowPart_spec hp hM
      have hde : d' + 1 ≤ e := by
        by_contra hgt
        exact hndvd (dvd_trans (Nat.pow_dvd_pow p (by omega)) hpd)
      have hpe_n : p ^ e ≤ n :=
        le_trans (heq ▸ Finset.le_sup (f := fun q => primePowPart q M) hpmem) hn
      have hdvd_per : p ^ e * (p - 1) ∣ universalPeriod M :=
        heq ▸ Finset.dvd_lcm hpmem
      rcases hdvd_per with ⟨k, hk⟩
      rw [hk, mul_comm (p ^ e * (p - 1)) k]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hde))
        (hshift hp (he1 hpM) (hf p hp) k n hpe_n)
  exact ⟨hfor _ fun p hp => (genHanna_prime_pow_periodic c u P hp).1,
    hfor _ fun p hp => (genHanna_prime_pow_periodic c u P hp).2⟩

/-- Specialization of universal all-modulus periodicity and Gauss self-modulus congruences to
OEIS A386645 (`a386645`) and its Hurwitz logarithm (`a386645Log`). -/
theorem a386645_universal_congruences :
    (∀ n : ℕ, 1 ≤ n → a386645 n % n = 1 % n ∧ n ∣ a386645Log n) ∧
      (∀ p e n : ℕ, Nat.Prime p → 1 ≤ e → p ^ e ≤ n →
        a386645 (n + p ^ e * (p - 1)) % p ^ e = a386645 n % p ^ e ∧
          a386645Log (n + p ^ e * (p - 1)) % p ^ e = a386645Log n % p ^ e) ∧
      (∀ M n : ℕ, 1 ≤ M → universalThreshold M ≤ n →
        a386645 (n + universalPeriod M) % M = a386645 n % M ∧
          a386645Log (n + universalPeriod M) % M = a386645Log n % M) := by
  have hmod : ∀ {a b m : ℕ}, ((m : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) → a % m = b % m := by
    intro a b m h
    exact Int.natCast_inj.mp (by
      simpa [Int.ModEq, Int.natCast_emod] using (Int.modEq_iff_dvd.mpr h).symm)
  refine ⟨fun n hn => ?_, fun p e n hp he hn => ?_, fun M n hM hn => ?_⟩
  · have hg := genHanna_self_modulus_congruences 1 1 []
    have h1 := hg.1 n hn; rw [← a386645_coe] at h1
    have h2 := hg.2 n hn; rw [← a386645Log_coe] at h2
    exact ⟨hmod (by simpa using h1), Int.natCast_dvd_natCast.mp h2⟩
  · have hp' := genHanna_prime_pow_periodic 1 1 [] hp
    have h1 := hp'.1 e n he hn; simp only [← a386645_coe] at h1
    have h2 := hp'.2 e n he hn; simp only [← a386645Log_coe] at h2
    exact ⟨hmod h1, hmod h2⟩
  · have hm := (genHanna_all_moduli_periodic 1 1 [] M hM).2.2 n hn
    have h1 := hm.1; simp only [← a386645_coe] at h1
    have h2 := hm.2; simp only [← a386645Log_coe] at h2
    exact ⟨hmod h1, hmod h2⟩

/-- Necessity of the full graded `p`-adic filtration: for every prime `p`, the class of sequences
periodic modulo `p^2` with period `p^2 * (p - 1)` for `n >= p^2` (without the level-1 congruence
modulo `p`) is not closed under `hurwitzMul`. Specifically, the indicator sequences
`F(n) = [n mod T = 0]` and `G(n) = [n mod T = p^2 mod T]` with `T = p^2 * (p - 1)` are strictly
periodic of period `T` for all `n >= 0`, yet `p^2` does not divide
`(hurwitzMul F G)(p^2 + T) - (hurwitzMul F G)(p^2)`. -/
theorem single_level_not_hurwitz_closed {p : ℕ} (hp : Nat.Prime p) :
    let T : ℕ := p ^ 2 * (p - 1)
    let F : ℕ → ℤ := fun n => if n % T = 0 then 1 else 0
    let G : ℕ → ℤ := fun n => if n % T = p ^ 2 % T then 1 else 0
    (∀ n : ℕ, F (n + T) = F n) ∧
      (∀ n : ℕ, G (n + T) = G n) ∧
      ¬ (((p ^ 2 : ℕ) : ℤ) ∣ (hurwitzMul F G (p ^ 2 + T) - hurwitzMul F G (p ^ 2))) := by
  intro T F G
  refine ⟨fun n => by simp [F, Nat.add_mod_right], fun n => by simp [G, Nat.add_mod_right], ?_⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · norm_num [T, F, G, hurwitzMul, Finset.sum_range_succ, Nat.choose]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp2_lt_T : p ^ 2 < T := by
      have : p ^ 2 * 1 < p ^ 2 * (p - 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp.pos)
      simpa [T] using this
    have hN : p ^ 2 + T = p ^ 3 := by
      dsimp [T]
      rw [pow_succ p 2, Nat.mul_sub_one, Nat.add_sub_cancel' (by nlinarith)]
    have hT_lt : T < p ^ 3 := by have : 0 < p ^ 2 := Nat.pow_pos hp.pos; omega
    have h2T : p ^ 3 < 2 * T := by
      dsimp [T]
      have h1 : p < 2 * (p - 1) := by omega
      calc p ^ 3 = p ^ 2 * p := pow_succ p 2
        _ < p ^ 2 * (2 * (p - 1)) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos hp.pos)
        _ = 2 * (p ^ 2 * (p - 1)) := by ring
    have heval1 : hurwitzMul F G (p ^ 2) = 1 := by
      unfold hurwitzMul
      rw [Finset.sum_eq_single 0]
      · simp [F, G]
      · intro k hk hk0
        have hlt : k < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp2_lt_T
        simp [F, Nat.mod_eq_of_lt hlt, hk0]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    have heval2 : hurwitzMul F G (p ^ 3) = 1 + (Nat.choose (p ^ 3) (p ^ 2) : ℤ) := by
      unfold hurwitzMul
      have hsub : ({0, T} : Finset ℕ) ⊆ Finset.range (p ^ 3 + 1) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega)]
        have hp3_mod : p ^ 3 % T = p ^ 2 % T := by rw [← hN, Nat.add_mod_right]
        have hp3_sub : p ^ 3 - T = p ^ 2 := by omega
        have hch : Nat.choose (p ^ 3) T = Nat.choose (p ^ 3) (p ^ 2) := by
          rw [← Nat.choose_symm (le_of_lt hT_lt), hp3_sub]
        simp [F, G, hp3_mod, hp3_sub, hch]
      · intro k hk hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hkle : k ≤ p ^ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnz : k % T ≠ 0 := by
          intro hm
          rcases Nat.dvd_of_mod_eq_zero hm with ⟨q, rfl⟩
          have hq2 : q < 2 := by nlinarith
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl
          · exact hnot.1 rfl
          · exact hnot.2 (mul_one T)
        simp [F, hnz]
    rw [hN, heval1, heval2, add_sub_cancel_left, Int.natCast_dvd_natCast]
    have hch_eq : Nat.choose (p ^ 3) (p ^ 2) = p * Nat.choose (p ^ 3 - 1) (p ^ 2 - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := 2))
      have hid := Nat.add_one_mul_choose_eq (p ^ 3 - 1) (p ^ 2 - 1)
      rw [Nat.sub_add_cancel (Nat.pow_pos hp.pos),
        Nat.sub_add_cancel (Nat.pow_pos hp.pos)] at hid
      calc p ^ 2 * Nat.choose (p ^ 3) (p ^ 2)
          = Nat.choose (p ^ 3) (p ^ 2) * p ^ 2 := mul_comm _ _
        _ = p ^ 3 * Nat.choose (p ^ 3 - 1) (p ^ 2 - 1) := hid.symm
        _ = p ^ 2 * (p * Nat.choose (p ^ 3 - 1) (p ^ 2 - 1)) := by rw [pow_succ]; ring
    have hnot_dvd : ∀ m : ℕ, m < p ^ 2 → ¬ p ∣ Nat.choose (p ^ 3 - 1) m := by
      intro m
      induction m with
      | zero => intro _; simpa using hp.not_dvd_one
      | succ m ihm =>
        intro hm hdvd
        have hp2_lt_p3 : p ^ 2 < p ^ 3 := by nlinarith
        have hstep : (m + 1) * Nat.choose (p ^ 3 - 1) (m + 1) =
            (p ^ 3 - (m + 1)) * Nat.choose (p ^ 3 - 1) m := by
          have h := Nat.choose_succ_right_eq (p ^ 3 - 1) m
          have hsub : p ^ 3 - 1 - m = p ^ 3 - (m + 1) := by omega
          rw [hsub] at h; linarith
        by_cases hpm : p ∣ (m + 1)
        · rcases hpm with ⟨q, hq⟩
          have hq_pos : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · omega
            · exact hpos
          have hq_lt : q < p := by rw [sq] at hm; nlinarith
          have hcanc : q * Nat.choose (p ^ 3 - 1) (m + 1) =
              (p ^ 2 - q) * Nat.choose (p ^ 3 - 1) m := by
            apply Nat.eq_of_mul_eq_mul_left hp.pos
            have hrhs : p * (p ^ 2 - q) = p ^ 3 - p * q := by
              rw [Nat.mul_sub, ← pow_succ']
            calc p * (q * Nat.choose (p ^ 3 - 1) (m + 1))
                = (m + 1) * Nat.choose (p ^ 3 - 1) (m + 1) := by rw [hq, mul_assoc]
              _ = (p ^ 3 - (m + 1)) * Nat.choose (p ^ 3 - 1) m := hstep
              _ = p * ((p ^ 2 - q) * Nat.choose (p ^ 3 - 1) m) := by
                  rw [hq, ← hrhs, mul_assoc]
          have hd2 : p ∣ (p ^ 2 - q) * Nat.choose (p ^ 3 - 1) m :=
            hcanc ▸ dvd_mul_of_dvd_right hdvd q
          have hnd_q : ¬ p ∣ (p ^ 2 - q) := by
            intro h
            have hadd := Nat.dvd_sub (dvd_pow_self p (by omega) : p ∣ p ^ 2) h
            rw [Nat.sub_sub_self (by nlinarith)] at hadd
            exact Nat.not_dvd_of_pos_of_lt hq_pos hq_lt hadd
          exact ihm (by omega) ((hp.dvd_mul.mp hd2).resolve_left hnd_q)
        · have hd2 : p ∣ (p ^ 3 - (m + 1)) * Nat.choose (p ^ 3 - 1) m :=
            hstep ▸ dvd_mul_of_dvd_right hdvd (m + 1)
          have hnd_m : ¬ p ∣ (p ^ 3 - (m + 1)) := by
            intro h
            have hadd := Nat.dvd_sub (dvd_pow_self p (by omega) : p ∣ p ^ 3) h
            rw [Nat.sub_sub_self (by omega)] at hadd
            exact hpm hadd
          exact ihm (by omega) ((hp.dvd_mul.mp hd2).resolve_left hnd_m)
    intro hdvd
    have hdvd' : p ∣ Nat.choose (p ^ 3 - 1) (p ^ 2 - 1) := by
      apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
      rw [← sq, ← hch_eq]; exact hdvd
    exact hnot_dvd (p ^ 2 - 1) (Nat.sub_lt (Nat.pow_pos hp.pos) Nat.one_pos) hdvd'

/-! ### Section 4. Fast Modular Verification, OEIS A386645, Companion A386644, and Halving -/

private def pascalRow : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
    let r := pascalRow n
    (List.range (n + 2)).map fun k =>
      (if k = 0 then 0 else r.getD (k - 1) 0) + r.getD k 0

private theorem pascalRow_getD : ∀ n k : ℕ, (pascalRow n).getD k 0 = (Nat.choose n k : ℤ)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [pascalRow, Nat.choose]
  | n + 1, 0 => by
    have h0 := pascalRow_getD n 0
    simp only [List.getD_eq_getElem?_getD, Nat.choose_zero_right, Nat.cast_one] at h0
    simp [pascalRow, h0]
  | n + 1, k + 1 => by
    by_cases hlt : k + 1 < n + 2
    · simp only [pascalRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        hlt, Option.map_some, Option.getD_some, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [← List.getD_eq_getElem?_getD, pascalRow_getD n k, pascalRow_getD n (k + 1),
        Nat.choose_succ_succ, Nat.cast_add]
    · have hgt : n + 1 < k + 1 := by omega
      have hlen : (pascalRow (n + 1)).length = n + 2 := by simp [pascalRow]
      rw [List.getD_eq_default _ _ (by omega), Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]

private def modMul (M : ℕ) (f g : List ℤ) (n : ℕ) : ℤ :=
  let row := pascalRow n
  ((List.range (n + 1)).map fun k =>
    row.getD k 0 * f.getD k 0 * g.getD (n - k) 0).sum % (M : ℤ)

private def modMulList (M : ℕ) (f g : List ℤ) (K : ℕ) : List ℤ :=
  (List.range (K + 1)).map (modMul M f g)

private def modPowAux (M K : ℕ) : ℕ → ℕ → List ℤ → List ℤ
  | _, 0, _ => (List.range (K + 1)).map fun j => if j = 0 then 1 % (M : ℤ) else 0
  | 0, _, _ => (List.range (K + 1)).map fun j => if j = 0 then 1 % (M : ℤ) else 0
  | fuel + 1, m + 1, f =>
    if m = 0 then (List.range (K + 1)).map fun j => f.getD j 0 % (M : ℤ)
    else
      let half := modPowAux M K fuel ((m + 1) / 2) (modMulList M f f K)
      if (m + 1) % 2 = 1 then modMulList M half f K else half

private def modPowList (M : ℕ) (f : List ℤ) (m K : ℕ) : List ℤ :=
  if K = 0 then [f.getD 0 0 ^ m % (M : ℤ)]
  else modPowAux M K m m f

private def modHannaStep (M : ℕ) (u v : ℤ) (st : List ℤ × List ℤ) : List ℤ × List ℤ :=
  let a := st.1
  let L := st.2
  let k := a.length
  let rowk := pascalRow k
  let rowk1 := pascalRow (k - 1)
  let an := (((List.range k).map fun i =>
    let m := i + 1
    let K := k - m
    let am := modPowList M a m K
    let base := (List.range (K + 1)).map fun j =>
      (am.getD j 0 + u * L.getD j 0 + if j = 1 then v else 0) % (M : ℤ)
    let bm := modPowList M base m K
    rowk.getD m 0 * bm.getD K 0).sum) % (M : ℤ)
  let Ln := (an - ((List.range (k - 1)).map fun j =>
    rowk1.getD j 0 * L.getD (j + 1) 0 * a.getD (k - 1 - j) 0).sum) % (M : ℤ)
  (a ++ [an], L ++ [Ln])

private def modHannaTable (M : ℕ) (u v : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1 % (M : ℤ)], [0])
  | n + 1 => modHannaStep M u v (modHannaTable M u v n)

private theorem list_sum_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := rfl

private theorem modMulList_spec {M K : ℕ} {fL gL : List ℤ} {f g : ℕ → ℤ}
    (hf : ∀ j ≤ K, (M : ℤ) ∣ (fL.getD j 0 - f j))
    (hg : ∀ j ≤ K, (M : ℤ) ∣ (gL.getD j 0 - g j)) :
    ∀ j ≤ K, (M : ℤ) ∣ ((modMulList M fL gL K).getD j 0 - hurwitzMul f g j) := by
  intro j hj
  have hlt : j < K + 1 := Nat.lt_succ_of_le hj
  have hget : (modMulList M fL gL K).getD j 0 = modMul M fL gL j := by
    simp [modMulList, List.getD_eq_getElem?_getD, hlt]
  rw [hget]
  have hmod : (M : ℤ) ∣
      (modMul M fL gL j - hurwitzMul (fun i => fL.getD i 0) (fun i => gL.getD i 0) j) := by
    unfold modMul hurwitzMul
    dsimp only
    simp only [pascalRow_getD]
    rw [list_sum_eq_finset_sum]
    set s := ∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℤ) * fL.getD k 0 * gL.getD (j - k) 0
    exact ⟨-(s / (M : ℤ)), by have := Int.emod_add_mul_ediv s (M : ℤ); linarith⟩
  have hcong := hurwitzMul_modEq (fun i hi => hf i (le_trans hi hj))
    (fun i hi => hg i (le_trans hi hj))
  simpa using dvd_add hmod hcong

private theorem hurwitzPow_sq (f : ℕ → ℤ) :
    ∀ q j : ℕ, hurwitzPow (hurwitzMul f f) q j = hurwitzPow f (2 * q) j
  | 0, _ => rfl
  | q + 1, j => by
    rw [Nat.mul_succ, hurwitzPow, hurwitzPow, hurwitzPow, hurwitzMul_assoc]
    exact hurwitzMul_congr (fun i _ => hurwitzPow_sq f q i) (fun _ _ => rfl)

private theorem modPowAux_zero {M K j : ℕ} (hj : j ≤ K) (z : List ℤ)
    (hz : z = (List.range (K + 1)).map fun i => if i = 0 then 1 % (M : ℤ) else 0) :
    (M : ℤ) ∣ (z.getD j 0 - hurwitzPow (fun _ => 0) 0 j) := by
  have hlt : j < K + 1 := Nat.lt_succ_of_le hj
  rw [hz]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    hlt, Option.map_some, Option.getD_some, hurwitzPow]
  cases j with
  | zero =>
    simp only [↓reduceIte, hurwitzOne]
    exact ⟨-(1 / (M : ℤ)), by have := Int.emod_add_mul_ediv (1 : ℤ) (M : ℤ); linarith⟩
  | succ _ => simp [hurwitzOne]

private theorem modPowAux_spec {M K : ℕ} :
    ∀ (fuel m : ℕ) {fL : List ℤ} {f : ℕ → ℤ}, m ≤ fuel →
      (∀ j ≤ K, (M : ℤ) ∣ (fL.getD j 0 - f j)) →
      ∀ j ≤ K, (M : ℤ) ∣ ((modPowAux M K fuel m fL).getD j 0 - hurwitzPow f m j)
  | 0, 0, _, _, _, _, _, hj => modPowAux_zero hj _ rfl
  | 0, _ + 1, _, _, hm, _, _, _ => absurd hm (by omega)
  | _ + 1, 0, _, _, _, _, _, hj => modPowAux_zero hj _ rfl
  | fuel + 1, m + 1, fL, f, hm, hf, j, hj => by
    simp only [modPowAux]
    by_cases h0 : m = 0
    · rw [if_pos h0]; subst h0
      have hlt : j < K + 1 := Nat.lt_succ_of_le hj
      have hget : ((List.range (K + 1)).map fun i => fL.getD i 0 % (M : ℤ)).getD j 0 =
          fL.getD j 0 % (M : ℤ) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hlt,
          Option.map_some, Option.getD_some]
      rw [hget]
      rw [show hurwitzPow f 1 j = f j from hurwitzOne_mul f j]
      have hmod : (M : ℤ) ∣ (fL.getD j 0 % (M : ℤ) - fL.getD j 0) :=
        ⟨-(fL.getD j 0 / (M : ℤ)), by
          have := Int.emod_add_mul_ediv (fL.getD j 0) (M : ℤ); linarith⟩
      simpa using dvd_add hmod (hf j hj)
    · rw [if_neg h0]
      have hle : (m + 1) / 2 ≤ fuel := by omega
      have hsq := modMulList_spec hf hf
      have hhalf : ∀ i ≤ K, (M : ℤ) ∣
          ((modPowAux M K fuel ((m + 1) / 2) (modMulList M fL fL K)).getD i 0 -
            hurwitzPow f (2 * ((m + 1) / 2)) i) := fun i hi => by
        rw [← hurwitzPow_sq]
        exact modPowAux_spec fuel ((m + 1) / 2) hle hsq i hi
      by_cases hodd : (m + 1) % 2 = 1
      · rw [if_pos hodd]
        have hdm : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
        have hres := modMulList_spec hhalf hf j hj
        have hp_eq : ∀ t : ℕ, t + 1 = m + 1 →
            hurwitzMul (hurwitzPow f t) f j = hurwitzPow f (m + 1) j := by
          intro t ht; rw [← ht]; rfl
        replace hp_eq := hp_eq (2 * ((m + 1) / 2)) hdm
        rwa [hp_eq] at hres
      · rw [if_neg hodd]
        have hdm : 2 * ((m + 1) / 2) = m + 1 := by omega
        have hres := hhalf j hj
        rwa [hdm] at hres

private theorem modPowList_spec {M K : ℕ} {fL : List ℤ} {f : ℕ → ℤ}
    (hf : ∀ j ≤ K, (M : ℤ) ∣ (fL.getD j 0 - f j)) (m : ℕ) :
    ∀ j ≤ K, (M : ℤ) ∣ ((modPowList M fL m K).getD j 0 - hurwitzPow f m j) := by
  unfold modPowList
  by_cases hK : K = 0
  · rw [if_pos hK]; subst hK
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp only [List.getD_cons_zero, hurwitzPow_zero_at]
    have h1 : (M : ℤ) ∣ (fL.getD 0 0 ^ m % (M : ℤ) - fL.getD 0 0 ^ m) :=
      ⟨-(fL.getD 0 0 ^ m / (M : ℤ)), by
        have := Int.emod_add_mul_ediv (fL.getD 0 0 ^ m) (M : ℤ); linarith⟩
    have h2 : (M : ℤ) ∣ (fL.getD 0 0 ^ m - f 0 ^ m) :=
      dvd_trans (hf 0 le_rfl) (sub_dvd_pow_sub_pow _ _ m)
    simpa using dvd_add h1 h2
  · rw [if_neg hK]
    exact modPowAux_spec m m le_rfl hf

private theorem modHannaTable_spec (M : ℕ) (u v : ℤ) (P : List ℤ)
    (hP : ∀ j, polyHurwitz P j = if j = 1 then v else 0) :
    ∀ N : ℕ, (modHannaTable M u v N).1.length = N + 1 ∧
      (modHannaTable M u v N).2.length = N + 1 ∧
      (∀ j ≤ N, (M : ℤ) ∣ ((modHannaTable M u v N).1.getD j 0 - genHannaSeq 1 u P j)) ∧
      (∀ j ≤ N, (M : ℤ) ∣ ((modHannaTable M u v N).2.getD j 0 - genHannaLog 1 u P j)) := by
  intro N
  have hmod_self : ∀ s : ℤ, (M : ℤ) ∣ (s % (M : ℤ) - s) := fun s =>
    ⟨-(s / (M : ℤ)), by have := Int.emod_add_mul_ediv s (M : ℤ); linarith⟩
  induction N with
  | zero =>
    refine ⟨rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simpa [modHannaTable, genHannaSeq_zero] using hmod_self 1
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp [modHannaTable, genHannaLog, hurwitzLog]
  | succ N ih =>
    obtain ⟨hla, hlL, ha, hL⟩ := ih
    set a := (modHannaTable M u v N).1
    set L := (modHannaTable M u v N).2
    refine ⟨by simp [modHannaTable, modHannaStep, a, hla],
      by simp [modHannaTable, modHannaStep, L, hlL], ?_, ?_⟩
    · have han : (M : ℤ) ∣
          ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - genHannaSeq 1 u P (N + 1)) := by
        have hget : (modHannaStep M u v (a, L)).1.getD (N + 1) 0 =
            (((List.range (N + 1)).map fun i =>
              let m := i + 1
              let K := N + 1 - m
              let am := modPowList M a m K
              let base := (List.range (K + 1)).map fun j =>
                (am.getD j 0 + u * L.getD j 0 + if j = 1 then v else 0) % (M : ℤ)
              let bm := modPowList M base m K
              (Nat.choose (N + 1) m : ℤ) * bm.getD K 0).sum) % (M : ℤ) := by
          dsimp only [modHannaStep]
          rw [List.getD_append_right _ _ _ _ (by omega)]
          simp only [hla, Nat.sub_self, List.getD_cons_zero, pascalRow_getD]
        rw [hget]
        set S := ((List.range (N + 1)).map fun i =>
          let m := i + 1
          let K := N + 1 - m
          let am := modPowList M a m K
          let base := (List.range (K + 1)).map fun j =>
            (am.getD j 0 + u * L.getD j 0 + if j = 1 then v else 0) % (M : ℤ)
          let bm := modPowList M base m K
          (Nat.choose (N + 1) m : ℤ) * bm.getD K 0).sum
        have hS : (M : ℤ) ∣ (S - genHannaSeq 1 u P (N + 1)) := by
          rw [genHannaSeq_rec, Finset.sum_range_succ']
          have hz : (Nat.choose (N + 1) 0 : ℤ) * genHannaBranch 1 u P 0 (N + 1 - 0) = 0 := by
            simp [genHannaBranch, hurwitzPow, hurwitzOne]
          rw [hz, add_zero]
          change (M : ℤ) ∣ (∑ i ∈ Finset.range (N + 1), _ - ∑ i ∈ Finset.range (N + 1), _)
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun i hi => ?_
          rw [← mul_sub]
          refine dvd_mul_of_dvd_right ?_ _
          set m := i + 1
          set K := N + 1 - m
          have hKN : K ≤ N := by omega
          have ham := modPowList_spec (fun j hj => ha j (le_trans hj hKN)) m
          refine modPowList_spec (fun j hj => ?_) m K le_rfl
          have hlt : j < K + 1 := Nat.lt_succ_of_le hj
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
            hlt, Option.map_some, Option.getD_some, hurwitzAdd, hurwitzSmul,
            one_mul, hP j]
          have h1 := hmod_self ((modPowList M a m K).getD j 0 + u * L.getD j 0 +
            if j = 1 then v else 0)
          have h2 : (M : ℤ) ∣ (((modPowList M a m K).getD j 0 -
              hurwitzPow (genHannaSeq 1 u P) m j) +
              u * (L.getD j 0 - genHannaLog 1 u P j)) :=
            dvd_add (ham j hj) (dvd_mul_of_dvd_right (hL j (le_trans hj hKN)) u)
          have h3 := dvd_add h1 h2
          simp only [← List.getD_eq_getElem?_getD]
          set aj := (modPowList M a m K).getD j 0
          have hring : (aj + u * L.getD j 0 + if j = 1 then v else 0) % (M : ℤ) -
              (aj + u * L.getD j 0 + if j = 1 then v else 0) +
              (aj - hurwitzPow (genHannaSeq 1 u P) m j +
                u * (L.getD j 0 - genHannaLog 1 u P j)) =
              (aj + u * L.getD j 0 + if j = 1 then v else 0) % (M : ℤ) -
                (hurwitzPow (genHannaSeq 1 u P) m j + u * genHannaLog 1 u P j +
                  if j = 1 then v else 0) := by ring
          rwa [hring] at h3
        simpa using dvd_add (hmod_self S) hS
      intro j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hget : (modHannaStep M u v (a, L)).1.getD j 0 = a.getD j 0 := by
          simp [modHannaStep, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show j < a.length by omega)]
        change (M : ℤ) ∣ ((modHannaStep M u v (a, L)).1.getD j 0 - _)
        rw [hget]; exact ha j (Nat.lt_succ_iff.mp hlt)
      · exact han
    · intro j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hget : (modHannaStep M u v (a, L)).2.getD j 0 = L.getD j 0 := by
          simp [modHannaStep, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show j < L.length by omega)]
        change (M : ℤ) ∣ ((modHannaStep M u v (a, L)).2.getD j 0 - _)
        rw [hget]; exact hL j (Nat.lt_succ_iff.mp hlt)
      · have han : (M : ℤ) ∣
            ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - genHannaSeq 1 u P (N + 1)) := by
          have hget : (modHannaStep M u v (a, L)).1.getD (N + 1) 0 =
              (((List.range (N + 1)).map fun i =>
                let m := i + 1
                let K := N + 1 - m
                let am := modPowList M a m K
                let base := (List.range (K + 1)).map fun i' =>
                  (am.getD i' 0 + u * L.getD i' 0 + if i' = 1 then v else 0) % (M : ℤ)
                let bm := modPowList M base m K
                (Nat.choose (N + 1) m : ℤ) * bm.getD K 0).sum) % (M : ℤ) := by
            dsimp only [modHannaStep]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            simp only [hla, Nat.sub_self, List.getD_cons_zero, pascalRow_getD]
          rw [hget]
          set S := ((List.range (N + 1)).map fun i =>
            let m := i + 1; let K := N + 1 - m
            let am := modPowList M a m K
            let base := (List.range (K + 1)).map fun i' =>
              (am.getD i' 0 + u * L.getD i' 0 + if i' = 1 then v else 0) % (M : ℤ)
            (Nat.choose (N + 1) m : ℤ) * (modPowList M base m K).getD K 0).sum
          have hS : (M : ℤ) ∣ (S - genHannaSeq 1 u P (N + 1)) := by
            rw [genHannaSeq_rec, Finset.sum_range_succ']
            rw [show (Nat.choose (N + 1) 0 : ℤ) * genHannaBranch 1 u P 0 (N + 1 - 0) = 0 from by
              simp [genHannaBranch, hurwitzPow, hurwitzOne], add_zero]
            change (M : ℤ) ∣ (∑ i ∈ Finset.range (N + 1), _ - ∑ i ∈ Finset.range (N + 1), _)
            rw [← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun i _ => ?_
            dsimp only; rw [← mul_sub]; refine dvd_mul_of_dvd_right ?_ _
            set m := i + 1; set K := N + 1 - m
            have hKN : K ≤ N := by omega
            have ham := modPowList_spec (fun i' hi' => ha i' (le_trans hi' hKN)) m
            refine modPowList_spec (fun i' hi' => ?_) m K le_rfl
            have hlt : i' < K + 1 := Nat.lt_succ_of_le hi'
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
              hlt, Option.map_some, Option.getD_some, hurwitzAdd, hurwitzSmul,
              one_mul, hP i']
            have h1 := hmod_self ((modPowList M a m K).getD i' 0 + u * L.getD i' 0 +
              if i' = 1 then v else 0)
            have h2 := dvd_add (ham i' hi')
              (dvd_mul_of_dvd_right (hL i' (le_trans hi' hKN)) u)
            have h3 := dvd_add h1 h2
            simp only [← List.getD_eq_getElem?_getD]
            set ai := (modPowList M a m K).getD i' 0
            have hring : (ai + u * L.getD i' 0 + if i' = 1 then v else 0) % (M : ℤ) -
                (ai + u * L.getD i' 0 + if i' = 1 then v else 0) +
                (ai - hurwitzPow (genHannaSeq 1 u P) m i' +
                  u * (L.getD i' 0 - genHannaLog 1 u P i')) =
                (ai + u * L.getD i' 0 + if i' = 1 then v else 0) % (M : ℤ) -
                  (hurwitzPow (genHannaSeq 1 u P) m i' + u * genHannaLog 1 u P i' +
                    if i' = 1 then v else 0) := by ring
            rwa [hring] at h3
          simpa using dvd_add (hmod_self S) hS
        have hgetL : (modHannaStep M u v (a, L)).2.getD (N + 1) 0 =
            ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 -
              ((List.range N).map fun i =>
                (Nat.choose N i : ℤ) * L.getD (i + 1) 0 * a.getD (N - i) 0).sum) % (M : ℤ) := by
          dsimp only [modHannaStep]
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
          simp only [hla, hlL, Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero,
            pascalRow_getD]
        change (M : ℤ) ∣ ((modHannaStep M u v (a, L)).2.getD (N + 1) 0 - _)
        rw [hgetL, genHannaLog, hurwitzLog_mul_self _ (genHannaSeq_zero 1 u P)]
        set T := ((List.range N).map fun i =>
          (Nat.choose N i : ℤ) * L.getD (i + 1) 0 * a.getD (N - i) 0).sum
        have hT : (M : ℤ) ∣ (T - ∑ i ∈ Finset.range N,
            (Nat.choose N i : ℤ) * genHannaLog 1 u P (i + 1) * genHannaSeq 1 u P (N - i)) := by
          change (M : ℤ) ∣ (∑ i ∈ Finset.range N, _ - ∑ i ∈ Finset.range N, _)
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun i hi => ?_
          have hilt : i < N := Finset.mem_range.mp hi
          have hrew : (Nat.choose N i : ℤ) * L.getD (i + 1) 0 * a.getD (N - i) 0 -
              (Nat.choose N i : ℤ) * genHannaLog 1 u P (i + 1) * genHannaSeq 1 u P (N - i) =
              (Nat.choose N i : ℤ) * ((L.getD (i + 1) 0 - genHannaLog 1 u P (i + 1)) *
                a.getD (N - i) 0 + genHannaLog 1 u P (i + 1) *
                (a.getD (N - i) 0 - genHannaSeq 1 u P (N - i))) := by ring
          rw [hrew]
          exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (hL _ (by omega)) _)
            (dvd_mul_of_dvd_right (ha _ (by omega)) _)) _
        have h1 := hmod_self ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - T)
        have h2 := dvd_sub han hT
        have h3 := dvd_add h1 h2
        have hring : ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - T) % (M : ℤ) -
            ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - T) +
            ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - genHannaSeq 1 u P (N + 1) -
              (T - ∑ i ∈ Finset.range N,
                (Nat.choose N i : ℤ) * genHannaLog 1 u P (i + 1) * genHannaSeq 1 u P (N - i))) =
            ((modHannaStep M u v (a, L)).1.getD (N + 1) 0 - T) % (M : ℤ) -
              (genHannaSeq 1 u P (N + 1) - ∑ i ∈ Finset.range N,
                (Nat.choose N i : ℤ) * genHannaLog 1 u P (i + 1) * genHannaSeq 1 u P (N - i)) := by
          ring
        rwa [hring] at h3

private theorem a386645_mod_eq_table {M N n : ℕ} (hM : 1 ≤ M) (hn : n ≤ N) :
    a386645 n % M = ((modHannaTable M 1 0 N).1.getD n 0 % (M : ℤ)).toNat := by
  have hd := (modHannaTable_spec M 1 0 [] (fun j => by simp [polyHurwitz]) N).2.2.1 n hn
  rw [← a386645_coe] at hd
  have hmeq : (a386645 n : ℤ) % (M : ℤ) = (modHannaTable M 1 0 N).1.getD n 0 % (M : ℤ) :=
    (Int.modEq_iff_dvd.mpr hd)
  have hnn : 0 ≤ (modHannaTable M 1 0 N).1.getD n 0 % (M : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, hmeq, Int.toNat_of_nonneg hnn]

private theorem a386645Log_mod_eq_table {M N n : ℕ} (hM : 1 ≤ M) (hn : n ≤ N) :
    a386645Log n % M = ((modHannaTable M 1 0 N).2.getD n 0 % (M : ℤ)).toNat := by
  have hd := (modHannaTable_spec M 1 0 [] (fun j => by simp [polyHurwitz]) N).2.2.2 n hn
  rw [← a386645Log_coe] at hd
  have hmeq : (a386645Log n : ℤ) % (M : ℤ) = (modHannaTable M 1 0 N).2.getD n 0 % (M : ℤ) :=
    Int.modEq_iff_dvd.mpr hd
  have hnn : 0 ≤ (modHannaTable M 1 0 N).2.getD n 0 % (M : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, hmeq, Int.toNat_of_nonneg hnn]

private theorem a386644_nonneg : ∀ n : ℕ, 1 ≤ genHannaSeq 1 0 [1] n := by
  have hpow_nn : ∀ {f : ℕ → ℤ}, (∀ j, 0 ≤ f j) → ∀ k j, 0 ≤ hurwitzPow f k j := by
    intro f hf k
    induction k with
    | zero => intro j; cases j <;> simp [hurwitzPow, hurwitzOne]
    | succ k ih =>
      intro j
      rw [hurwitzPow, hurwitzMul]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih i)) (hf _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [genHannaSeq_zero]
    | succ m =>
      rw [genHannaSeq_rec, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
        genHannaBranch_zero, Nat.cast_one, one_mul]
      suffices h0 : 0 ≤ ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) k : ℤ) * genHannaBranch 1 0 [1] k (m + 1 - k) by linarith
      refine Finset.sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) ?_
      cases k with
      | zero => simp [genHannaBranch, hurwitzPow, hurwitzOne]
      | succ r =>
        let aTrunc : ℕ → ℤ := fun j => if j ≤ m then genHannaSeq 1 0 [1] j else 0
        have haT : ∀ j, 0 ≤ aTrunc j := fun j => by
          by_cases hj : j ≤ m
          · simp only [aTrunc, hj, ↓reduceIte]; linarith [ih j (Nat.lt_succ_of_le hj)]
          · simp [aTrunc, hj]
        have heq : genHannaBranch 1 0 [1] (r + 1) (m + 1 - (r + 1)) =
            hurwitzPow (hurwitzAdd (hurwitzPow aTrunc (r + 1)) (polyHurwitz [1]))
              (r + 1) (m + 1 - (r + 1)) := by
          refine hurwitzPow_congr (fun j hj => ?_) (r + 1) _ le_rfl
          have hjm : j ≤ m := by omega
          simp only [hurwitzAdd, hurwitzSmul, one_mul, zero_mul, add_zero]
          congr 1
          exact hurwitzPow_congr
            (fun i hi => by simp [aTrunc, show i ≤ m by omega]) (r + 1) j le_rfl
        rw [heq]
        refine hpow_nn (fun j => add_nonneg (hpow_nn haT _ j) ?_) _ _
        cases j with
        | zero => simp [polyHurwitz]
        | succ s => cases s <;> simp [polyHurwitz]

private theorem a386644_coe (n : ℕ) : (a386644 n : ℤ) = genHannaSeq 1 0 [1] n :=
  Int.toNat_of_nonneg (by linarith [a386644_nonneg n])

private theorem a386644_mod_eq_table {M N n : ℕ} (hM : 1 ≤ M) (hn : n ≤ N) :
    a386644 n % M = ((modHannaTable M 0 1 N).1.getD n 0 % (M : ℤ)).toNat := by
  have hP : ∀ j, polyHurwitz [1] j = if j = 1 then (1 : ℤ) else 0 := by
    intro j; cases j with
    | zero => simp [polyHurwitz]
    | succ s => cases s <;> simp [polyHurwitz]
  have hd := (modHannaTable_spec M 0 1 [1] hP N).2.2.1 n hn
  rw [← a386644_coe] at hd
  have hmeq : (a386644 n : ℤ) % (M : ℤ) = (modHannaTable M 0 1 N).1.getD n 0 % (M : ℤ) :=
    Int.modEq_iff_dvd.mpr hd
  have hnn : 0 ≤ (modHannaTable M 0 1 N).1.getD n 0 % (M : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, hmeq, Int.toNat_of_nonneg hnn]

private theorem periodic_from_base {f : ℕ → ℕ} {M n₀ T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ n ≥ n₀, f (n + T) % M = f n % M) (n : ℕ) (hn : n₀ ≤ n) :
    ∃ m : ℕ, n₀ ≤ m ∧ m < n₀ + T ∧ m % T = n % T ∧ f n % M = f m % M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < n₀ + T
    · exact ⟨n, hn, hlt, rfl, rfl⟩
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih (n - T) (by omega) (by omega)
      refine ⟨m, hm1, hm2, ?_, ?_⟩
      · rw [hm3, ← Nat.mod_add_div (n - T) T]
        have : n = (n - T) + T := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
        simp
      · have : n = (n - T) + T := by omega
        conv_lhs => rw [this]
        rw [hper (n - T) (by omega), hm4]

/-- Initial terms of OEIS A386645 (`a(0..7) = [1, 1, 5, 46, 665, 13416, 350227, 11254300]`),
its Hurwitz logarithm (`l(0..7) = [0, 1, 4, 33, 460, 9185, 239406, 7704403]`), and companion
OEIS A386644 (`a386644(0..7) = [1, 1, 5, 34, 437, 7996, 191497, 5679178]`). -/
theorem a386645_initial_values :
    [a386645 0, a386645 1, a386645 2, a386645 3, a386645 4, a386645 5, a386645 6, a386645 7] =
      [1, 1, 5, 46, 665, 13416, 350227, 11254300] ∧
    [a386645Log 0, a386645Log 1, a386645Log 2, a386645Log 3, a386645Log 4, a386645Log 5,
      a386645Log 6, a386645Log 7] = [0, 1, 4, 33, 460, 9185, 239406, 7704403] ∧
    [a386644 0, a386644 1, a386644 2, a386644 3, a386644 4, a386644 5, a386644 6, a386644 7] =
      [1, 1, 5, 34, 437, 7996, 191497, 5679178] := by
  have ht : modHannaTable 0 1 0 7 =
      ([1, 1, 5, 46, 665, 13416, 350227, 11254300],
       [0, 1, 4, 33, 460, 9185, 239406, 7704403]) := rfl
  have ht44 : (modHannaTable 0 0 1 7).1 = [1, 1, 5, 34, 437, 7996, 191497, 5679178] := rfl
  have hspec := (modHannaTable_spec 0 1 0 [] (fun j => by simp [polyHurwitz]) 7).2.2
  have hspec44 := (modHannaTable_spec 0 0 1 [1] (fun j => by
    rcases j with _ | _ | r <;> simp [polyHurwitz]) 7).2.2.1
  have ha : ∀ n ≤ 7, a386645 n = ((modHannaTable 0 1 0 7).1.getD n 0).toNat := fun n hn => by
    have h := sub_eq_zero.mp (zero_dvd_iff.mp (by simpa using hspec.1 n hn))
    simp [a386645, ← h]
  have hl : ∀ n ≤ 7, a386645Log n = ((modHannaTable 0 1 0 7).2.getD n 0).toNat := fun n hn => by
    have h := sub_eq_zero.mp (zero_dvd_iff.mp (by simpa using hspec.2 n hn))
    simp [a386645Log, ← h]
  have ha44 : ∀ n ≤ 7, a386644 n = ((modHannaTable 0 0 1 7).1.getD n 0).toNat := fun n hn => by
    have h := sub_eq_zero.mp (zero_dvd_iff.mp (by simpa using hspec44 n hn))
    simp [a386644, ← h]
  refine ⟨?_, ?_, ?_⟩
  · simp [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega), ha 4 (by omega),
      ha 5 (by omega), ha 6 (by omega), ha 7 (by omega), ht]
  · simp [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega), hl 4 (by omega),
      hl 5 (by omega), hl 6 (by omega), hl 7 (by omega), ht]
  · simp [ha44 0 (by omega), ha44 1 (by omega), ha44 2 (by omega), ha44 3 (by omega),
      ha44 4 (by omega), ha44 5 (by omega), ha44 6 (by omega), ha44 7 (by omega), ht44]

/-- Exact closed-form modulo-2 and modulo-3 residue laws for OEIS A386645 and its Hurwitz logarithm
(encoding `A(x) = cosh(x) + x (mod 2)`, `log A(x) = sinh(x) (mod 2)`,
`A(x) = E_{3,0}(x) - E_{3,1}(-x) - x^2/2! (mod 3)`, and
`log A(x) = E_{3,1}(x) + E_{3,2}(-x) (mod 3)`). -/
theorem a386645_mod2_and_mod3 :
    (∀ n : ℕ, a386645 n % 2 = if n = 1 then 1 else [1, 0].getD (n % 2) 0) ∧
      (∀ n : ℕ, a386645Log n % 2 = n % 2) ∧
      (∀ n : ℕ, a386645 n % 3 = if n = 2 then 2 else [1, 1, 0, 1, 2, 0].getD (n % 6) 0) ∧
      (∀ n : ℕ, a386645Log n % 3 = [0, 1, 1, 0, 1, 2].getD (n % 6) 0) := by
  have ht2 : modHannaTable 2 1 0 3 = ([1, 1, 1, 0], [0, 1, 0, 1]) := by
    rfl
  have ht3 : modHannaTable 3 1 0 8 =
      ([1, 1, 2, 1, 2, 0, 1, 1, 0], [0, 1, 1, 0, 1, 2, 0, 1, 1]) := by
    have hs : ∀ k, modHannaTable 3 1 0 (k + 1) = modHannaStep 3 1 0 (modHannaTable 3 1 0 k) :=
      fun _ => rfl
    have h6 : modHannaTable 3 1 0 6 = ([1, 1, 2, 1, 2, 0, 1], [0, 1, 1, 0, 1, 2, 0]) := rfl
    have h7 : modHannaTable 3 1 0 7 = ([1, 1, 2, 1, 2, 0, 1, 1], [0, 1, 1, 0, 1, 2, 0, 1]) := by
      rw [hs 6, h6]; rfl
    rw [hs 7, h7]; rfl
  have hp2 : ∀ n ≥ 2, a386645 (n + 2) % 2 = a386645 n % 2 ∧
      a386645Log (n + 2) % 2 = a386645Log n % 2 := fun n hn => by
    simpa using a386645_universal_congruences.2.1 2 1 n Nat.prime_two le_rfl (by simpa using hn)
  have hp3 : ∀ n ≥ 3, a386645 (n + 6) % 3 = a386645 n % 3 ∧
      a386645Log (n + 6) % 3 = a386645Log n % 3 := fun n hn => by
    simpa using a386645_universal_congruences.2.1 3 1 n Nat.prime_three le_rfl (by simpa using hn)
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · by_cases hn : n < 2
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;>
        (rw [a386645_mod_eq_table (N := 3) (by omega) (by omega), ht2]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        periodic_from_base (T := 2) (by omega) (fun k hk => (hp2 k hk).1) n (by omega)
      have hne1 : n ≠ 1 := by omega
      rw [if_neg hne1, hm4, ← hm3]
      have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl <;>
        (rw [a386645_mod_eq_table (N := 3) (by omega) (by omega), ht2]; simp)
  · by_cases hn : n < 2
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;>
        (rw [a386645Log_mod_eq_table (N := 3) (by omega) (by omega), ht2]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        periodic_from_base (T := 2) (by omega) (fun k hk => (hp2 k hk).2) n (by omega)
      rw [hm4, ← hm3]
      have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl <;>
        (rw [a386645Log_mod_eq_table (N := 3) (by omega) (by omega), ht2]; simp)
  · by_cases hn : n < 3
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        (rw [a386645_mod_eq_table (N := 8) (by omega) (by omega), ht3]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        periodic_from_base (T := 6) (by omega) (fun k hk => (hp3 k hk).1) n (by omega)
      rw [if_neg (by omega), hm4, ← hm3]
      have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386645_mod_eq_table (N := 8) (by omega) (by omega), ht3]; simp)
  · by_cases hn : n < 3
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        (rw [a386645Log_mod_eq_table (N := 8) (by omega) (by omega), ht3]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        periodic_from_base (T := 6) (by omega) (fun k hk => (hp3 k hk).2) n (by omega)
      rw [hm4, ← hm3]
      have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386645Log_mod_eq_table (N := 8) (by omega) (by omega), ht3]; simp)

/-- Sharp modulo-6 theorem for OEIS A386645 and its Hurwitz logarithm:
(1) `a386645 n % 6 = [1, 4, 3, 4, 5, 0][n % 6]` holds if and only if `n != 1` and `n != 2`
    (with minimal eventual period `6`, sole exceptions `a(1) mod 6 = 1` and `a(2) mod 6 = 5`);
(2) `a386645Log n % 6 = [0, 1, 4, 3, 4, 5][n % 6]` holds for EVERY `n : Nat` (zero preperiod);
(3) `a386645 n % 6 = a386645Log (n + 1) % 6` holds if and only if `n != 1` and `n != 2`. -/
theorem a386645_mod6_sharp :
    (∀ n : ℕ, a386645 n % 6 = [1, 4, 3, 4, 5, 0].getD (n % 6) 0 ↔ n ≠ 1 ∧ n ≠ 2) ∧
      (∀ n : ℕ, a386645Log n % 6 = [0, 1, 4, 3, 4, 5].getD (n % 6) 0) ∧
      (∀ n : ℕ, a386645 n % 6 = a386645Log (n + 1) % 6 ↔ n ≠ 1 ∧ n ≠ 2) ∧
      (∀ T : ℕ, 1 ≤ T → (∃ N : ℕ, ∀ n ≥ N, a386645 (n + T) % 6 = a386645 n % 6) → 6 ∣ T) := by
  obtain ⟨ha2, hl2, ha3, hl3⟩ := a386645_mod2_and_mod3
  have hcrt6 : ∀ x y : ℕ, y < 6 → x % 2 = y % 2 → x % 3 = y % 3 → x % 6 = y := by
    intro x y hy h2 h3; omega
  have ha6 : ∀ n : ℕ, a386645 n % 6 = [1, 4, 3, 4, 5, 0].getD (n % 6) 0 ↔ n ≠ 1 ∧ n ≠ 2 := by
    intro n
    have h2 := ha2 n; have h3 := ha3 n
    by_cases hn1 : n = 1
    · subst hn1; simp at h2 h3; simp; omega
    · by_cases hn2 : n = 2
      · subst hn2; simp at h2 h3; simp; omega
      · simp only [hn1, hn2, ↓reduceIte, ne_eq, not_false_eq_true, and_self, iff_true] at h2 h3 ⊢
        have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
          omega
        rcases hr with h | h | h | h | h | h
        · have h2' : n % 2 = 0 := by omega
          rw [h2'] at h2; rw [h] at h3 ⊢; exact hcrt6 _ 1 (by omega) h2 h3
        · have h2' : n % 2 = 1 := by omega
          rw [h2'] at h2; rw [h] at h3 ⊢; exact hcrt6 _ 4 (by omega) h2 h3
        · have h2' : n % 2 = 0 := by omega
          rw [h2'] at h2; rw [h] at h3 ⊢; exact hcrt6 _ 3 (by omega) h2 h3
        · have h2' : n % 2 = 1 := by omega
          rw [h2'] at h2; rw [h] at h3 ⊢; exact hcrt6 _ 4 (by omega) h2 h3
        · have h2' : n % 2 = 0 := by omega
          rw [h2'] at h2; rw [h] at h3 ⊢; exact hcrt6 _ 5 (by omega) h2 h3
        · have h2' : n % 2 = 1 := by omega
          rw [h2'] at h2; rw [h] at h3 ⊢; exact hcrt6 _ 0 (by omega) h2 h3
  have hl6 : ∀ n : ℕ, a386645Log n % 6 = [0, 1, 4, 3, 4, 5].getD (n % 6) 0 := by
    intro n
    have h2 := hl2 n; have h3 := hl3 n
    have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases hr with h | h | h | h | h | h <;> (rw [h] at h3 ⊢; simp at h3 ⊢; omega)
  have hshift : ∀ n : ℕ, [0, 1, 4, 3, 4, 5].getD ((n + 1) % 6) 0 =
      [1, 4, 3, 4, 5, 0].getD (n % 6) 0 := by
    intro n
    have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases hr with h | h | h | h | h | h
    · have : (n + 1) % 6 = 1 := by omega
      simp [h, this]
    · have : (n + 1) % 6 = 2 := by omega
      simp [h, this]
    · have : (n + 1) % 6 = 3 := by omega
      simp [h, this]
    · have : (n + 1) % 6 = 4 := by omega
      simp [h, this]
    · have : (n + 1) % 6 = 5 := by omega
      simp [h, this]
    · have : (n + 1) % 6 = 0 := by omega
      simp [h, this]
  refine ⟨ha6, hl6, fun n => by rw [hl6 (n + 1), hshift]; exact ha6 n, fun T _ ⟨N, hN⟩ => ?_⟩
  set m := 6 * (N + 1)
  have hm0 := hN (m + 5) (by omega)
  have hv1 := (ha6 (m + 5)).mpr ⟨by omega, by omega⟩
  have hv2 := (ha6 (m + 5 + T)).mpr ⟨by omega, by omega⟩
  rw [show (m + 5) % 6 = 5 by omega] at hv1
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hv1
  rw [hv1] at hm0
  rw [hm0] at hv2
  have hr : T % 6 = 0 ∨ T % 6 = 1 ∨ T % 6 = 2 ∨ T % 6 = 3 ∨ T % 6 = 4 ∨ T % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · rw [show (m + 5 + T) % 6 = 0 by omega] at hv2; simp at hv2
  · rw [show (m + 5 + T) % 6 = 1 by omega] at hv2; simp at hv2
  · rw [show (m + 5 + T) % 6 = 2 by omega] at hv2; simp at hv2
  · rw [show (m + 5 + T) % 6 = 3 by omega] at hv2; simp at hv2
  · rw [show (m + 5 + T) % 6 = 4 by omega] at hv2; simp at hv2

/-- Complete resolution of Paul D. Hanna's companion conjecture on OEIS A386644
(`A(x) = sum_{k >= 0} (A(x)^k + x)^k * x^k / k!`, Aug 08 2025): `a386644` is the unique sequence
`a : Nat -> Nat` satisfying `IsA386644Egf (natEgf a)`, satisfies
`a386644 n % 6 = [1, 4, 3, 4, 5, 4][n % 6]`
if and only if `n != 1` and `n != 2` (in particular for all `n > 6`), and is eventually periodic
modulo every positive integer `M >= 1` with period `universalPeriod M`. -/
theorem a386644_resolution :
    (∃! a : ℕ → ℕ, IsA386644Egf (natEgf a)) ∧
      IsA386644Egf (natEgf a386644) ∧
      (∀ n : ℕ, a386644 n % 6 = [1, 4, 3, 4, 5, 4].getD (n % 6) 0 ↔ n ≠ 1 ∧ n ≠ 2) ∧
      (∀ M n : ℕ, 1 ≤ M → universalThreshold M ≤ n →
        a386644 (n + universalPeriod M) % M = a386644 n % M) := by
  have his : IsA386644Egf (natEgf a386644) := by
    have heq : natEgf a386644 = intEgf (genHannaSeq 1 0 [1]) := by
      ext n; simp [natEgf, intEgf, ← a386644_coe]
    rw [heq, isA386644Egf_iff_gen]; exact intEgf_isGenHannaEgf 1 0 [1]
  have huniq : ∃! a : ℕ → ℕ, IsA386644Egf (natEgf a) := by
    refine ⟨a386644, his, fun a ha => ?_⟩
    have hu := (existsUnique_genHannaEgf 1 0 [1]).unique
      ((isA386644Egf_iff_gen _).mp ha) ((isA386644Egf_iff_gen _).mp his)
    funext n
    have hc := congrArg (PowerSeries.coeff n) hu
    simp only [natEgf, PowerSeries.coeff_mk] at hc
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : (a n : ℚ) = (a386644 n : ℚ) := (div_left_inj' hfn).mp hc
    exact_mod_cast hq
  have hmod : ∀ {a b m : ℕ}, ((m : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) → a % m = b % m := by
    intro a b m h
    exact Int.natCast_inj.mp (by
      simpa [Int.ModEq, Int.natCast_emod] using (Int.modEq_iff_dvd.mpr h).symm)
  have hall : ∀ M n : ℕ, 1 ≤ M → universalThreshold M ≤ n →
      a386644 (n + universalPeriod M) % M = a386644 n % M := by
    intro M n hM hn
    have hd := ((genHanna_all_moduli_periodic 1 0 [1] M hM).2.2 n hn).1
    simp only [← a386644_coe] at hd; exact hmod hd
  have ht2 : (modHannaTable 2 0 1 3).1 = [1, 1, 1, 0] := by
    rfl
  have ht3 : (modHannaTable 3 0 1 8).1 = [1, 1, 2, 1, 2, 1, 1, 1, 0] := by
    have hs : ∀ k, modHannaTable 3 0 1 (k + 1) = modHannaStep 3 0 1 (modHannaTable 3 0 1 k) :=
      fun _ => rfl
    have h6 : modHannaTable 3 0 1 6 = ([1, 1, 2, 1, 2, 1, 1], [0, 1, 1, 0, 1, 0, 0]) := rfl
    have h7 : modHannaTable 3 0 1 7 = ([1, 1, 2, 1, 2, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1]) := by
      rw [hs 6, h6]; rfl
    rw [hs 7, h7]; rfl
  have hp2 : ∀ n ≥ 2, a386644 (n + 2) % 2 = a386644 n % 2 := fun n hn => by
    have hd := (genHanna_prime_pow_periodic 1 0 [1] Nat.prime_two).1 1 n le_rfl (by simpa using hn)
    simp only [← a386644_coe] at hd; exact hmod (by simpa using hd)
  have hp3 : ∀ n ≥ 3, a386644 (n + 6) % 3 = a386644 n % 3 := fun n hn => by
    have hd :=
      (genHanna_prime_pow_periodic 1 0 [1] Nat.prime_three).1 1 n le_rfl (by simpa using hn)
    simp only [← a386644_coe] at hd; exact hmod (by simpa using hd)
  have ha2 : ∀ n : ℕ, a386644 n % 2 = if n = 1 then 1 else [1, 0].getD (n % 2) 0 := by
    intro n
    by_cases hn : n < 2
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;>
        (rw [a386644_mod_eq_table (N := 3) (by omega) (by omega), ht2]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := periodic_from_base (by omega) hp2 n (by omega)
      rw [if_neg (by omega), hm4, ← hm3]
      have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl <;>
        (rw [a386644_mod_eq_table (N := 3) (by omega) (by omega), ht2]; simp)
  have ha3 : ∀ n : ℕ, a386644 n % 3 = if n = 2 then 2 else [1, 1, 0, 1, 2, 1].getD (n % 6) 0 := by
    intro n
    by_cases hn : n < 3
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        (rw [a386644_mod_eq_table (N := 8) (by omega) (by omega), ht3]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := periodic_from_base (by omega) hp3 n (by omega)
      rw [if_neg (by omega), hm4, ← hm3]
      have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386644_mod_eq_table (N := 8) (by omega) (by omega), ht3]; simp)
  refine ⟨huniq, his, fun n => ?_, hall⟩
  have h2 := ha2 n; have h3 := ha3 n
  by_cases hn1 : n = 1
  · subst hn1; simp at h2 h3 ⊢; omega
  · by_cases hn2 : n = 2
    · subst hn2; simp at h2 h3 ⊢; omega
    · simp only [hn1, hn2, ↓reduceIte, ne_eq, not_false_eq_true, and_self, iff_true] at h2 h3 ⊢
      have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · rw [show n % 2 = 0 by omega] at h2; rw [h] at h3 ⊢; simp at h2 h3 ⊢; omega
      · rw [show n % 2 = 1 by omega] at h2; rw [h] at h3 ⊢; simp at h2 h3 ⊢; omega
      · rw [show n % 2 = 0 by omega] at h2; rw [h] at h3 ⊢; simp at h2 h3 ⊢; omega
      · rw [show n % 2 = 1 by omega] at h2; rw [h] at h3 ⊢; simp at h2 h3 ⊢; omega
      · rw [show n % 2 = 0 by omega] at h2; rw [h] at h3 ⊢; simp at h2 h3 ⊢; omega
      · rw [show n % 2 = 1 by omega] at h2; rw [h] at h3 ⊢; simp at h2 h3 ⊢; omega

/-- Sharp 2-adic period-halving and optimality contrast modulo `4` and `8`:
(1) `a386645 n % 4 = [1, 0, 3, 0][n % 4]` if and only if `n notin {1, 2, 3}` (minimal period `4`);
(2) `a386645 n % 8 = [1, 0, 3, 4][n % 4]` if and only if `n notin {1, 2, 3}` (the period halves
    from the universal bound `2^3 * (2 - 1) = 8` to minimal eventual period `4`);
(3) by contrast, both the Hurwitz logarithm `a386645Log n % 8 = [0, 1, 2, 3, 4, 1, 6, 3][n % 8]`
    (`n notin {2, 3}`) and the companion sequence `a386644 n % 8 = [1, 0, 5, 6, 5, 4, 1, 2][n % 8]`
    (`n notin {1, 3}`) attain the full universal period `8` with no eventual period `4`, proving
    sharpness of `universalPeriod (2^3) = 8`. -/
theorem a386645_two_adic_halving_and_sharpness :
    (∀ n : ℕ, a386645 n % 4 = [1, 0, 3, 0].getD (n % 4) 0 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3) ∧
      (∀ n : ℕ, a386645 n % 8 = [1, 0, 3, 4].getD (n % 4) 0 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3) ∧
      (∀ n : ℕ, a386645Log n % 8 = [0, 1, 2, 3, 4, 1, 6, 3].getD (n % 8) 0 ↔ n ≠ 2 ∧ n ≠ 3) ∧
      (∀ n : ℕ, a386644 n % 8 = [1, 0, 5, 6, 5, 4, 1, 2].getD (n % 8) 0 ↔ n ≠ 1 ∧ n ≠ 3) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, a386645Log (n + 4) % 8 = a386645Log n % 8) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, a386644 (n + 4) % 8 = a386644 n % 8) := by
  have ht8 : modHannaTable 8 1 0 15 =
      ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0, 3, 4, 1, 0, 3, 4],
       [0, 1, 4, 1, 4, 1, 6, 3, 0, 1, 2, 3, 4, 1, 6, 3]) := by
    have hs : ∀ k, modHannaTable 8 1 0 (k + 1) = modHannaStep 8 1 0 (modHannaTable 8 1 0 k) :=
      fun _ => rfl
    have h6 : modHannaTable 8 1 0 6 = ([1, 1, 5, 6, 1, 0, 3], [0, 1, 4, 1, 4, 1, 6]) := rfl
    have h7 : modHannaTable 8 1 0 7 = ([1, 1, 5, 6, 1, 0, 3, 4], [0, 1, 4, 1, 4, 1, 6, 3]) := by
      rw [hs 6, h6]; rfl
    have h8 : modHannaTable 8 1 0 8 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1], [0, 1, 4, 1, 4, 1, 6, 3, 0]) := by rw [hs 7, h7]; rfl
    have h9 : modHannaTable 8 1 0 9 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0], [0, 1, 4, 1, 4, 1, 6, 3, 0, 1]) := by rw [hs 8, h8]; rfl
    have h10 : modHannaTable 8 1 0 10 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0, 3], [0, 1, 4, 1, 4, 1, 6, 3, 0, 1, 2]) := by
      rw [hs 9, h9]; rfl
    have h11 : modHannaTable 8 1 0 11 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0, 3, 4], [0, 1, 4, 1, 4, 1, 6, 3, 0, 1, 2, 3]) := by
      rw [hs 10, h10]; rfl
    have h12 : modHannaTable 8 1 0 12 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0, 3, 4, 1],
         [0, 1, 4, 1, 4, 1, 6, 3, 0, 1, 2, 3, 4]) := by rw [hs 11, h11]; rfl
    have h13 : modHannaTable 8 1 0 13 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0, 3, 4, 1, 0],
         [0, 1, 4, 1, 4, 1, 6, 3, 0, 1, 2, 3, 4, 1]) := by rw [hs 12, h12]; rfl
    have h14 : modHannaTable 8 1 0 14 =
        ([1, 1, 5, 6, 1, 0, 3, 4, 1, 0, 3, 4, 1, 0, 3],
         [0, 1, 4, 1, 4, 1, 6, 3, 0, 1, 2, 3, 4, 1, 6]) := by rw [hs 13, h13]; rfl
    rw [hs 14, h14]; rfl
  have ht44 : (modHannaTable 8 0 1 15).1 =
      [1, 1, 5, 2, 5, 4, 1, 2, 1, 0, 5, 6, 5, 4, 1, 2] := by
    have hs : ∀ k, modHannaTable 8 0 1 (k + 1) = modHannaStep 8 0 1 (modHannaTable 8 0 1 k) :=
      fun _ => rfl
    have h6 : modHannaTable 8 0 1 6 = ([1, 1, 5, 2, 5, 4, 1], [0, 1, 4, 5, 0, 1, 0]) := rfl
    have h7 : modHannaTable 8 0 1 7 = ([1, 1, 5, 2, 5, 4, 1, 2], [0, 1, 4, 5, 0, 1, 0, 7]) := by
      rw [hs 6, h6]; rfl
    have h8 : modHannaTable 8 0 1 8 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1], [0, 1, 4, 5, 0, 1, 0, 7, 0]) := by rw [hs 7, h7]; rfl
    have h9 : modHannaTable 8 0 1 9 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1, 0], [0, 1, 4, 5, 0, 1, 0, 7, 0, 1]) := by rw [hs 8, h8]; rfl
    have h10 : modHannaTable 8 0 1 10 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1, 0, 5], [0, 1, 4, 5, 0, 1, 0, 7, 0, 1, 0]) := by
      rw [hs 9, h9]; rfl
    have h11 : modHannaTable 8 0 1 11 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1, 0, 5, 6], [0, 1, 4, 5, 0, 1, 0, 7, 0, 1, 0, 7]) := by
      rw [hs 10, h10]; rfl
    have h12 : modHannaTable 8 0 1 12 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1, 0, 5, 6, 5],
         [0, 1, 4, 5, 0, 1, 0, 7, 0, 1, 0, 7, 0]) := by rw [hs 11, h11]; rfl
    have h13 : modHannaTable 8 0 1 13 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1, 0, 5, 6, 5, 4],
         [0, 1, 4, 5, 0, 1, 0, 7, 0, 1, 0, 7, 0, 1]) := by rw [hs 12, h12]; rfl
    have h14 : modHannaTable 8 0 1 14 =
        ([1, 1, 5, 2, 5, 4, 1, 2, 1, 0, 5, 6, 5, 4, 1],
         [0, 1, 4, 5, 0, 1, 0, 7, 0, 1, 0, 7, 0, 1, 0]) := by rw [hs 13, h13]; rfl
    rw [hs 14, h14]; rfl
  have hp8 : ∀ n ≥ 8, a386645 (n + 8) % 8 = a386645 n % 8 ∧
      a386645Log (n + 8) % 8 = a386645Log n % 8 := fun n hn => by
    simpa using a386645_universal_congruences.2.1 2 3 n Nat.prime_two (by omega) (by simpa using hn)
  have ha8 : ∀ n : ℕ, a386645 n % 8 = [1, 0, 3, 4].getD (n % 4) 0 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 := by
    intro n
    by_cases hn : n < 8
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386645_mod_eq_table (N := 15) (by omega) (by omega), ht8]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        periodic_from_base (T := 8) (by omega) (fun k hk => (hp8 k hk).1) n (by omega)
      have hm4' : m % 4 = n % 4 := by omega
      simp only [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, ne_eq,
        not_false_eq_true, and_self, iff_true, hm4, ← hm4']
      have : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386645_mod_eq_table (N := 15) (by omega) (by omega), ht8]; rfl)
  have ha4 : ∀ n : ℕ, a386645 n % 4 = [1, 0, 3, 0].getD (n % 4) 0 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 := by
    intro n
    have h48 : a386645 n % 4 = (a386645 n % 8) % 4 := by omega
    by_cases hn : n < 4
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (rw [h48, a386645_mod_eq_table (N := 15) (by omega) (by omega), ht8]; simp)
    · have h8 := (ha8 n).mpr ⟨by omega, by omega, by omega⟩
      simp only [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, ne_eq,
        not_false_eq_true, and_self, iff_true, h48, h8]
      have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h]
  have hl8 : ∀ n : ℕ,
      a386645Log n % 8 = [0, 1, 2, 3, 4, 1, 6, 3].getD (n % 8) 0 ↔ n ≠ 2 ∧ n ≠ 3 := by
    intro n
    by_cases hn : n < 8
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386645Log_mod_eq_table (N := 15) (by omega) (by omega), ht8]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        periodic_from_base (T := 8) (by omega) (fun k hk => (hp8 k hk).2) n (by omega)
      simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, ne_eq, not_false_eq_true, and_self,
        iff_true, hm4, ← hm3]
      have : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386645Log_mod_eq_table (N := 15) (by omega) (by omega), ht8]; rfl)
  have ha44_8 : ∀ n : ℕ,
      a386644 n % 8 = [1, 0, 5, 6, 5, 4, 1, 2].getD (n % 8) 0 ↔ n ≠ 1 ∧ n ≠ 3 := by
    have hp44 : ∀ k ≥ 8, a386644 (k + 8) % 8 = a386644 k % 8 := fun k hk => by
      have hd := (genHanna_prime_pow_periodic 1 0 [1] Nat.prime_two).1 3 k (by omega)
        (by simpa using hk)
      simp only [← a386644_coe] at hd
      exact Int.natCast_inj.mp (by
        simpa [Int.ModEq, Int.natCast_emod] using (Int.modEq_iff_dvd.mpr (by simpa using hd)).symm)
    intro n
    by_cases hn : n < 8
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386644_mod_eq_table (N := 15) (by omega) (by omega), ht44]; simp)
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := periodic_from_base (T := 8) (by omega) hp44 n (by omega)
      simp only [show n ≠ 1 by omega, show n ≠ 3 by omega, ne_eq, not_false_eq_true, and_self,
        iff_true, hm4, ← hm3]
      have : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a386644_mod_eq_table (N := 15) (by omega) (by omega), ht44]; rfl)
  refine ⟨ha4, ha8, hl8, ha44_8, ?_, ?_⟩
  · rintro ⟨N, hN⟩
    have h := hN (8 * (N + 1)) (by omega)
    have h1 := (hl8 (8 * (N + 1))).mpr ⟨by omega, by omega⟩
    have h2 := (hl8 (8 * (N + 1) + 4)).mpr ⟨by omega, by omega⟩
    rw [show 8 * (N + 1) % 8 = 0 by omega] at h1
    rw [show (8 * (N + 1) + 4) % 8 = 4 by omega] at h2
    simp at h1 h2; omega
  · rintro ⟨N, hN⟩
    have h := hN (8 * (N + 1)) (by omega)
    have h1 := (ha44_8 (8 * (N + 1))).mpr ⟨by omega, by omega⟩
    have h2 := (ha44_8 (8 * (N + 1) + 4)).mpr ⟨by omega, by omega⟩
    rw [show 8 * (N + 1) % 8 = 0 by omega] at h1
    rw [show (8 * (N + 1) + 4) % 8 = 4 by omega] at h2
    simp at h1 h2; omega

/-- Main theorem resolving Paul D. Hanna's conjecture on OEIS A386645 (Aug 08 2025): there exists a
unique sequence `a : Nat -> Nat` whose exponential generating function `sum_{n >= 0} a(n) * x^n /
n!`
satisfies `A(x) = sum_{k >= 0} (A(x)^k + log(A(x)))^k * x^k / k!` with `A(0) = 1`, and for every
integer `n > 6`, `a(n) mod 6` equals `[1, 4, 3, 4, 5, 0][n mod 6]`. -/
theorem oeis_a386645 :
    (∃! a : ℕ → ℕ, IsA386645Egf (PowerSeries.mk fun n => (a n : ℚ) / (Nat.factorial n : ℚ))) ∧
      ∀ a : ℕ → ℕ, IsA386645Egf (PowerSeries.mk fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) →
        ∀ n : ℕ, 6 < n → a n % 6 = [1, 4, 3, 4, 5, 0].getD (n % 6) 0 := by
  refine ⟨existsUnique_a386645_seq, fun a ha n hn => ?_⟩
  have heq : a = a386645 := existsUnique_a386645_seq.unique ha a386645_isEgf
  rw [heq]
  exact (a386645_mod6_sharp.1 n).mpr ⟨by omega, by omega⟩

end OeisA386645

end
