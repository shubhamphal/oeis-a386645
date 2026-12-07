# OeisA386645

Lean 4 and Mathlib formalization resolving the modulo-6 periodicity conjecture of Paul D. Hanna for OEIS A386645 (https://oeis.org/A386645) together with the companion modulo-6 periodicity conjecture for OEIS A386644 (https://oeis.org/A386644), and establishing universal eventual modular periodicity for a general family of implicit self-referential Hurwitz exponential generating functions.

## Mathematical Summary

For integers `c >= 0`, `u`, and any integer polynomial `P(x)` with `P(0) = 0`, consider the unique rational formal power series `A(x) = sum_{n >= 0} a(n) x^n / n!` with `A(0) = 1` satisfying

```text
A(x) = sum_{k >= 0} (A(x)^(c * k) + u * log A(x) + P(x))^k * x^k / k!,
```

and let `log A(x) = sum_{n >= 1} l(n) x^n / n!`. Specializing to `(c, u, P) = (1, 1, [])` gives OEIS A386645, and `(c, u, P) = (1, 0, [1])` gives OEIS A386644.

The formalization proves:

- Existence, uniqueness, and Hurwitz integrality of `A(x)` for every `(c, u, P)` (`OeisA386645.existsUnique_genHannaEgf`, `OeisA386645.lean#L757`), together with equivalence of the polynomial-power and exponential functional equations for A386645 (`OeisA386645.isA386645Egf_iff_expFormula`, `OeisA386645.lean#L815`).
- Unique solvability over `Nat`, strict positivity, lower growth bounds, and zero radius of convergence for A386645 via labeled fiber configurations (`OeisA386645.existsUnique_a386645_seq`, `OeisA386645.lean#L2359`; `OeisA386645.a386645_positivity_and_growth`, `OeisA386645.lean#L2476`).
- Divided-power Frobenius lifting, Hurwitz Gauss congruences for the logarithm, and the universal self-modulus congruences `a(n) = 1 (mod n)` and `l(n) = 0 (mod n)` for all `n >= 1` (`OeisA386645.hurwitzPow_prime_pow_cong_one`, `OeisA386645.lean#L2862`; `OeisA386645.genHanna_finite_branch_reduction`, `OeisA386645.lean#L3089`; `OeisA386645.hurwitzLog_dvd_of_cong_one`, `OeisA386645.lean#L3219`; `OeisA386645.genHanna_self_modulus_congruences`, `OeisA386645.lean#L3392`).
- The graded `p`-adic binomial Hopf-coideal congruence (`OeisA386645.binomial_hopf_coideal_congruence`, `OeisA386645.lean#L4822`), unital subring and polynomial closure of the graded `p`-adic Hurwitz filtration `InPadicHurwitzFiltration` (`OeisA386645.lean#L4916`, `OeisA386645.hurwitz_padic_filtration_subring`, `OeisA386645.lean#L5026`), failure of ungraded single-level closure for every prime `p` (`OeisA386645.single_level_not_hurwitz_closed`, `OeisA386645.lean#L5275`), and universal eventual periodicity modulo every prime power `p^e` (`OeisA386645.genHanna_prime_pow_periodic`, `OeisA386645.lean#L5046`) and every integer `M >= 1` (`OeisA386645.genHanna_all_moduli_periodic`, `OeisA386645.lean#L5178`; `OeisA386645.a386645_universal_congruences`, `OeisA386645.lean#L5243`) with period `T(M) = lcm_{p | M} p^{v_p(M)} (p - 1)` and threshold `N(M) = max_{p | M} p^{v_p(M)} <= M`.
- Exact initial terms for `0 <= n <= 7` (`OeisA386645.a386645_initial_values`, `OeisA386645.lean#L5864`), sharp modulo-2 and modulo-3 laws (`OeisA386645.a386645_mod2_and_mod3`, `OeisA386645.lean#L5899`), the sharp biconditional modulo-6 law `a386645 n % 6 = [1, 4, 3, 4, 5, 0].getD (n % 6) 0 <-> n != 1 /\ n != 2` with minimal period `6` and pure periodicity of `a386645Log n % 6` (`OeisA386645.a386645_mod6_sharp`, `OeisA386645.lean#L5968`), the direct statement of the OEIS A386645 conjecture for all `n > 6` (`OeisA386645.oeis_a386645`, `OeisA386645.lean#L6281`), the companion sharp modulo-6 resolution `a386644 n % 6 = [1, 4, 3, 4, 5, 4].getD (n % 6) 0 <-> n != 1 /\ n != 2` (`OeisA386645.a386644_resolution`, `OeisA386645.lean#L6045`), and 2-adic period halving of `a386645 n % 8` to period `4` together with sharpness of period `8` for `a386645Log` and `a386644` (`OeisA386645.a386645_two_adic_halving_and_sharpness`, `OeisA386645.lean#L6136`).

## Scope

All theorems depend solely on `propext`, `Classical.choice`, and `Quot.sound` and use the single Mathlib import `Mathlib.RingTheory.PowerSeries.Log`. Characterizing the exact minimal eventual period `T_min(M) | T(M)` for arbitrary prime powers `2^e` (`e >= 4`, where period halving beyond `T(2^e) = 2^e` is evaluated only explicitly at `e = 3` here) and determining exact super-factorial asymptotic equivalents for `a386645 n` remain outside the scope of this formalization.

## Repository Layout

- `OeisA386645.lean` -- self-contained definitions and proofs (`0` `sorry`, `0` custom axioms).
- `Challenge.lean` -- public definitions and theorem statements with `sorry` placeholders for kernel verification.
- `Solution.lean` -- wrapper importing `OeisA386645` for comparator verification.
- `comparator.json` -- configuration for `leanprover/comparator` across all 20 exported theorems.
- `formalization.yaml` -- Palomar schema `v0.4` metadata and line-level alignment.
- `paper/oeis_a386645.tex` and `paper/oeis_a386645.pdf` -- accompanying exposition.

## Build and Verification

Using the pinned Lean toolchain (`leanprover/lean4:v4.35.0-rc2` from `lean-toolchain`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## License

Licensed under Apache-2.0 (`LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
