module

public import DartLean.Slop.Polynomial.PolynomialPrime
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Radicals.MSystem
public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Products.PiPrimeIdeal
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_34` (2-primal)

DART records `PROP_000034` as having exactly one positive metaproperty: polynomial rings
(`METAPROP_000012`, "if `R` has the property then so does `R[X]`"). This is the classical
theorem that 2-primality passes to polynomial rings — Shin, *Prime ideals and sheaf
representation of a pseudo symmetric ring*, Trans. Amer. Math. Soc. **184** (1973); Kwak,
*Prime radicals of skew-polynomial rings*, Int. J. Math. Sci. **2** (2003) (the `σ = id` case of
Theorem 12); Bhat–Raina, *Ore Extensions over 2-primal Rings*, Vietnam J. Math. **36** (2008)
(the `σ = id, δ = 0` case) — usually deduced from Amitsur's `P(R[X]) = P(R)[X]`
(Canad. J. Math. **8** (1956), 355–361).

The proof here goes directly through the minimal-prime correspondence proved in
`DartLean/Slop/Polynomial/PolynomialPrime.lean`, which needs no radical theory and no Zorn's lemma. -/

section



/-! ### Primeness across the two-sided ideal correspondence

The two-sided ideal correspondence itself (`Corner.push`, `Corner.cornerOf`,
`Corner.twoSidedOrderIso`, …) lives in `DartLean/Slop/Matrix/CornerMorita.lean`'s `TwoSidedIdeals`
section — it is not specific to `P_34`. What's specific here is that `push`/`cornerOf` also match
up **primeness** in the elementwise sense of `DartLean.IsPrimeIdeal` (`isPrimeIdeal_push_iff`), so
by `minimal_orderIso_iff` they match up *minimal* primes — which is exactly what `MP_8_P_34`
(2-primal) runs on.
-/

namespace P34

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

open Corner (push cornerOf mem_push mem_cornerOf cornerOf_push push_ne_top ne_top_of_push_ne_top
  mem_push_of_corner_mul twoSidedOrderIso)

/-- **Primeness matches up across the correspondence.**  Both directions are elementwise Peirce
computations; neither uses fullness. -/
theorem isPrimeIdeal_push_iff {J : TwoSidedIdeal he.Corner} :
    IsPrimeIdeal J ↔ IsPrimeIdeal (push he J) := by
  constructor
  · rintro ⟨hne, hJ⟩
    refine ⟨push_ne_top he hne, ?_⟩
    intro x y hxy
    by_cases hx : x ∈ push he J
    · exact Or.inl hx
    refine Or.inr ?_
    rw [mem_push] at hx
    simp only [not_forall] at hx
    obtain ⟨s, t, hs⟩ := hx
    rw [mem_push]
    intro s' t'
    have hclaim : ∀ q : he.Corner,
        Corner.proj he (s * x * t) * q * Corner.proj he (s' * y * t') ∈ J := by
      intro q
      have hmem := (mem_push he).1 (hxy (t * q.val * s')) s t'
      have hval : Corner.proj he (s * (x * (t * q.val * s') * y) * t')
          = Corner.proj he (s * x * t) * q * Corner.proj he (s' * y * t') := by
        refine Subtype.ext ?_
        change e * (s * (x * (t * q.val * s') * y) * t') * e
          = e * (s * x * t) * e * q.val * (e * (s' * y * t') * e)
        have h1 : e * q.val = q.val := Corner.mul_val he q
        have h2 : q.val * e = q.val := Corner.val_mul he q
        refine Eq.symm ?_
        calc e * (s * x * t) * e * q.val * (e * (s' * y * t') * e)
            = e * (s * x * t) * (e * q.val) * (e * (s' * y * t') * e) := by
              simp only [mul_assoc]
          _ = e * (s * x * t) * q.val * (e * (s' * y * t') * e) := by rw [h1]
          _ = e * (s * x * t) * (q.val * e) * ((s' * y * t') * e) := by simp only [mul_assoc]
          _ = e * (s * x * t) * q.val * ((s' * y * t') * e) := by rw [h2]
          _ = e * (s * (x * (t * q.val * s') * y) * t') * e := by simp only [mul_assoc]
      rwa [hval] at hmem
    rcases hJ _ _ hclaim with h | h
    · exact absurd h hs
    · exact h
  · rintro ⟨hne, hP⟩
    refine ⟨ne_top_of_push_ne_top he hne, ?_⟩
    intro a b hab
    rcases hP a.val b.val (mem_push_of_corner_mul he hab) with h | h
    · exact Or.inl (Corner.mem_of_val_mem_push he h)
    · exact Or.inr (Corner.mem_of_val_mem_push he h)

/-- **Minimal primes match up.** -/
theorem minimal_isPrimeIdeal_push_iff (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
    (J : TwoSidedIdeal he.Corner) :
    Minimal IsPrimeIdeal J ↔ Minimal IsPrimeIdeal (push he J) := by
  exact minimal_orderIso_iff (p := IsPrimeIdeal) (q := IsPrimeIdeal)
    (twoSidedOrderIso he hfull) (fun _ => isPrimeIdeal_push_iff he) J

/-- **The trace of a prime on a corner is prime.**  If `I` is a prime two-sided ideal of `R` with
`e ∉ I`, then `I ∩ eRe` is a prime two-sided ideal of `eRe`.  **No fullness** — the only
computation is the Peirce absorption `a (e r e) b = a r b` for `a, b ∈ eRe`.

This is the fullness-free replacement for `push`/`twoSidedOrderIso` in the `MP_7` direction: `push`
already carries primeness both ways without fullness (`isPrimeIdeal_push_iff`), but *minimality* of
`push J` needs the order isomorphism.  Going the other way — from a minimal prime `I` of `R` down
to `cornerOf I` — needs only this lemma. -/
theorem isPrimeIdeal_cornerOf {I : TwoSidedIdeal R} (hI : IsPrimeIdeal I) (heI : e ∉ I) :
    IsPrimeIdeal (cornerOf he I) := by
  refine ⟨fun htop => heI ?_, fun a b hab => ?_⟩
  · have h1 : (1 : he.Corner) ∈ cornerOf he I := htop ▸ trivial
    have h2 : (1 : he.Corner).val ∈ I := (mem_cornerOf he).1 h1
    have hone : (1 : he.Corner).val = e := rfl
    rwa [hone] at h2
  · have hall : ∀ r : R, a.val * r * b.val ∈ I := by
      intro r
      have h := (mem_cornerOf he).1 (hab (Corner.proj he r))
      have hval : (a * Corner.proj he r * b : he.Corner).val = a.val * r * b.val := by
        change a.val * (e * r * e) * b.val = a.val * r * b.val
        calc a.val * (e * r * e) * b.val = (a.val * e) * r * (e * b.val) := by simp only [mul_assoc]
          _ = a.val * r * b.val := by rw [Corner.val_mul he a, Corner.mul_val he b]
      rwa [hval] at h
    rcases hI.2 a.val b.val hall with h | h
    · exact Or.inl ((mem_cornerOf he).2 h)
    · exact Or.inr ((mem_cornerOf he).2 h)

end P34


end

/-- **Polynomial rings.** `R` 2-primal implies `R[X]` 2-primal.

Given a minimal prime `Q` of `R[X]`, `minimalPrime_polynomial` identifies it as `P[X]` for
`P = C⁻¹(Q)` a minimal prime of `R`; the 2-primality of `R` makes `P` completely prime, and
`isPrime_asIdeal_twoSidedPolynomialIdeal` ("`R/P` a domain implies `(R/P)[X]` a domain") makes `P[X]`
completely prime. -/
@[dart_metaproperty]
theorem MP_12_P_34 : MP_12 P_34 := by
  dsimp [MP_12, P_34, RingProperty.left]
  intro R _ h Q hQ
  obtain ⟨hmin, heq⟩ := minimalPrime_polynomial hQ
  rw [heq]
  exact isPrime_asIdeal_twoSidedPolynomialIdeal (h _ hmin)

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000034`).

Degenerate: *every* commutative ring is 2-primal, and the center of any ring is commutative, so
the hypothesis on `R` is never used (not even the minimality of the prime).  In a commutative ring
`IsPrimeIdeal P` — `∀ a b, (∀ r, a * r * b ∈ P) → a ∈ P ∨ b ∈ P` — is *equivalent* to complete
primeness of `P.asIdeal`, because `a * r * b = r * (a * b)`, so `a * b ∈ P` already gives the whole
family `a * r * b ∈ P`. -/
theorem P_34_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_34 R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro P hP
    refine ⟨(asIdeal_ne_top_iff P).mpr hP.1.1, ?_⟩
    intro a b hab
    refine hP.1.2 a b fun r ↦ ?_
    rw [show a * r * b = r * (a * b) by ring]
    exact P.mul_mem_left r _ (TwoSidedIdeal.mem_asIdeal.mp hab)

@[dart_metaproperty]
theorem MP_10_P_34 : MP_10 P_34 :=
  MP_10_of_forall_isMulCommutative P_34 P_34_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000034`).

Degenerate, exactly as `MP_10_P_34` above: every commutative ring is 2-primal, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_34 : MP_9 P_34 :=
  MP_9_of_forall_isMulCommutative P_34 P_34_of_isMulCommutative

/-! ### Full-idempotent corners (`MP_8`) -/

/-- **A full corner of a 2-primal ring is 2-primal.**  DART-unrecorded (`METAPROP_000008` has no
record for `PROP_000034`).

**Consistency with DART's own data**: `PROP_000034` is recorded `MP_1` (Morita) **and** `MP_2`
(matrix rings) **false** — indeed `Mₙ(k)` for `n ≥ 2` has `⊥` as its unique minimal prime and `⊥`
is not completely prime — so the whole Morita failure sits on the matrix leg and `MP_8` is free to
hold, exactly as for `P_7`, `P_92`, `P_98`, `P_104`, `P_105`.

The engine is new and reusable: **the two-sided ideal correspondence across a full corner**,
`DartLean/Slop/RingProperties/P_34/Meta.lean`.  For a full `e`,

```
push J = {x | ∀ r s, e r x s e ∈ J}     and     cornerOf I = I ∩ eRe
```

are mutually inverse, monotone maps between `TwoSidedIdeal (eRe)` and `TwoSidedIdeal R`
(`Corner.twoSidedOrderIso`; only `push ∘ cornerOf = id` uses `1 = ∑ aᵢ e bᵢ`), and they match up
elementwise primeness (`P34.isPrimeIdeal_push_iff`) hence, by `minimal_orderIso_iff`, *minimal*
primes.  Given a minimal prime `Q` of `eRe`, the ideal `P := push Q` is then a minimal prime of
`R`, so it is completely prime by hypothesis; and for `a b : eRe` with `a * b ∈ Q` we get
`a.1 * b.1 ∈ P`, hence `a.1 ∈ P` or `b.1 ∈ P`, hence `a ∈ Q` or `b ∈ Q` by
`Corner.val_mem_push_iff`.

Conceptually this is the statement that the lower nilradical is a corner-compatible radical,
`Nil_*(eRe) = e Nil_*(R) e`, combined with Shin's characterisation of 2-primality; the ideal
correspondence proves it without ever mentioning either.  Shin, *Prime ideals and sheaf
representation of a pseudo symmetric ring*, Trans. Amer. Math. Soc. **184** (1973) 43–60,
Prop. 1.11; Marks, *A taxonomy of 2-primal rings*, J. Algebra **266** (2003) 494–520, §2. -/
@[dart_metaproperty]
theorem MP_8_P_34 : MP_8 P_34 := by
  dsimp [MP_8, P_34, RingProperty.left]
  intro R _ e he hfull h Q hQ
  have hP : Minimal IsPrimeIdeal (Corner.push he Q) :=
    (P34.minimal_isPrimeIdeal_push_iff he hfull Q).mp hQ
  have hprime := h _ hP
  refine ⟨(asIdeal_ne_top_iff Q).mpr hQ.1.1, ?_⟩
  intro a b hab
  have hab' : a.val * b.val ∈ (Corner.push he Q).asIdeal := by
    rw [TwoSidedIdeal.mem_asIdeal]
    exact (Corner.val_mem_push_iff he).mpr (TwoSidedIdeal.mem_asIdeal.mp hab)
  rcases hprime.mem_or_mem hab' with hx | hx
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr
      ((Corner.val_mem_push_iff he).mp (TwoSidedIdeal.mem_asIdeal.mp hx)))
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr
      ((Corner.val_mem_push_iff he).mp (TwoSidedIdeal.mem_asIdeal.mp hx)))

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000034`).  **Strictly stronger than `MP_8_P_34`: no fullness.**

`MP_8_P_34` transports minimal primes *upwards* along `Corner.twoSidedOrderIso`, and that order
isomorphism is exactly where `1 = ∑ᵢ aᵢ e bᵢ` enters (`Corner.push_cornerOf`).  Running the
correspondence in the other direction avoids it entirely:

1. `J` minimal prime of `eRe` ⟹ `Corner.push he J` is prime in `R`
   (`P34.isPrimeIdeal_push_iff`, fullness-free), and `e ∉ push J` — otherwise `1 ∈ J` by
   `Corner.val_mem_push_iff`, contradicting `J ≠ ⊤`.
2. Choose a **minimal** prime `I ≤ push J` of `R` (`exists_isMinimalPrimeIdeal_le`,
   `DartLean/Slop/Radicals/MSystem.lean`; Zorn on `m`-systems).  Then `e ∉ I`.
3. `Corner.cornerOf he I = I ∩ eRe` is prime in `eRe` (the new fullness-free
   `P34.isPrimeIdeal_cornerOf`: `a (e r e) b = a r b` for `a, b ∈ eRe`), and it is `≤ cornerOf
   (push J) = J` (`Corner.cornerOf_push`, also fullness-free).  Minimality of `J` forces
   `cornerOf I = J`.
4. `P_34 R` says `I` is *completely* prime, and complete primeness passes to the trace on `eRe`
   verbatim, since `(a * b).val = a.val * b.val`.

Conceptually this is `Nil_*(eRe) = e · Nil_*(R) · e` — valid for **every** idempotent, not only
full ones — together with Shin's characterisation of 2-primality.  Shin, *Prime ideals and sheaf
representation of a pseudo symmetric ring*, Trans. Amer. Math. Soc. **184** (1973) 43–60,
Prop. 1.11; Marks, *A taxonomy of 2-primal rings*, J. Algebra **266** (2003) 494–520, §2; Lam,
*Corner ring theory: a generalization of Peirce decompositions I*, in *Algebras, Rings and their
Representations*, World Scientific (2006).

The degenerate idempotent `e = 0` is harmless: the zero ring has no proper two-sided ideal, hence
no prime, so the predicate is vacuous there. -/
@[dart_metaproperty]
theorem MP_7_P_34 : MP_7 P_34 := by
  dsimp [MP_7, P_34, RingProperty.left]
  intro R _ e he h J hJ
  have hpush : IsPrimeIdeal (Corner.push he J) := (P34.isPrimeIdeal_push_iff he).mp hJ.1
  obtain ⟨I, hImin, hIle⟩ := exists_isMinimalPrimeIdeal_le hpush
  have hone : (1 : he.Corner).val = e := rfl
  have heI : e ∉ I := by
    intro hmem
    have hep : (1 : he.Corner).val ∈ Corner.push he J := by rw [hone]; exact hIle hmem
    exact hJ.1.1 (TwoSidedIdeal.eq_top J ((Corner.val_mem_push_iff he).mp hep))
  have hcorner : IsPrimeIdeal (Corner.cornerOf he I) := P34.isPrimeIdeal_cornerOf he hImin.1 heI
  have hle : Corner.cornerOf he I ≤ J := by
    rw [← Corner.cornerOf_push he J]
    exact Corner.cornerOf_mono he hIle
  have hEq : Corner.cornerOf he I = J := le_antisymm hle (hJ.2 hcorner hle)
  have hIprime := h I hImin
  refine ⟨(asIdeal_ne_top_iff J).mpr hJ.1.1, ?_⟩
  intro a b hab
  have hab' : a.val * b.val ∈ I.asIdeal := by
    rw [TwoSidedIdeal.mem_asIdeal]
    have : a * b ∈ Corner.cornerOf he I := by rw [hEq]; exact TwoSidedIdeal.mem_asIdeal.mp hab
    exact (Corner.mem_cornerOf he).1 this
  have hback : ∀ q : he.Corner, q.val ∈ I → q ∈ J.asIdeal := by
    intro q hq
    rw [TwoSidedIdeal.mem_asIdeal, ← hEq]
    exact (Corner.mem_cornerOf he).2 hq
  rcases hIprime.mem_or_mem hab' with hx | hx
  · exact Or.inl (hback a (TwoSidedIdeal.mem_asIdeal.mp hx))
  · exact Or.inr (hback b (TwoSidedIdeal.mem_asIdeal.mp hx))

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property holds for every commutative
ring (`P_34_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13` is *not* free:
the completion `NCAdicCompletion` of a noncommutative ring need not be commutative, and it is
refuted (`not_MP_13_P_34` in `MetaRefutations.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000034`).  Degenerate, exactly as `MP_9_P_34`/`MP_10_P_34`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_34 : MP_11 P_34 :=
  MP_11_of_forall_isMulCommutative P_34 P_34_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000034`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_34 : MP_15 P_34 :=
  MP_15_of_forall_isMulCommutative P_34 P_34_of_isMulCommutative

/-! ### Finite products (`MP_5`) — **TRUE**

DART-unrecorded (`METAPROP_000005` has no record for `PROP_000034`) — `MP_5`/`MP_6` wall-clearing
pass.  Classical: Marks, *Direct product and power series formations over 2-primal
rings*, in *Advances in Ring Theory* (Granville, OH, 1996), Birkhäuser (1997), 239–245, where the
finite case is the easy half and the failure for infinite products (`not_MP_6_P_34`) is the
point of the paper.  In radical language it is `Nil_*(∏ᵢRᵢ) = ∏ᵢNil_*(Rᵢ)` (true for **any** index
type) versus `N(∏ᵢRᵢ) = ∏ᵢN(Rᵢ)` (needs a *uniform* nilpotency exponent, hence `Finite ι`).

Machinery: `DartLean/Slop/Products/PiPrimeIdeal.lean`, the `TwoSidedIdeal` prime theory of a finite product
that Mathlib supplies only for one-sided `Ideal`s.  The coordinate idempotents `e i = Pi.single i 1`
satisfy `e i * x * e j = 0` for `i ≠ j`, so primeness of `P` puts all but at most one of them inside
`P`, while `∑ᵢ e i = 1 ∉ P` — a *finite* sum, the only use of `Finite ι` — leaves exactly one `i₀`
outside (`PiPrime.exists_single_notMem`, `PiPrime.single_mem_of_ne`).  `P` is then recovered from
its `i₀`-th projection (`PiPrime.mem_iff_proj`), and primeness (`isPrimeIdeal_proj`), minimality
(`minimal_isPrimeIdeal_proj`, via the `comap` of a smaller prime along `Pi.evalRingHom`) and
complete primeness (`isPrime_asIdeal_of_proj`) all transfer.  No `TwoSidedIdeal.map` is needed:
the evaluation map is split by `Pi.single`, so `PiTwoSidedIdeal.proj` — the literal image — is
already a two-sided ideal. -/

/-- **Finite products.**  A finite product of 2-primal rings is 2-primal.  See the section
docstring; the work is in `DartLean/Slop/Products/PiPrimeIdeal.lean`. -/
@[dart_metaproperty]
theorem MP_5_P_34 : MP_5 P_34 := by
  classical
  dsimp [MP_5, P_34, RingProperty.left]
  intro ι _ _ R _ h P hP
  obtain ⟨i₀, h₀⟩ := PiPrime.exists_single_notMem hP.1
  have hother : ∀ i ≠ i₀, (PiPrime.e i : ∀ j, R j) ∈ P := fun i hi =>
    PiPrime.single_mem_of_ne hP.1 h₀ hi
  exact PiPrime.isPrime_asIdeal_of_proj hP.1 hother
    (h i₀ _ (PiPrime.minimal_isPrimeIdeal_proj hP h₀))

/-! ### Arbitrary products (`MP_6`) — **REFUTED**

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000034`).

2-primality is a statement about the *prime* ideals of the ring, but it has a nilpotency shadow:
a completely prime ideal absorbs every nilpotent element (`mem_of_isNilpotent`), so in a 2-primal
ring every nilpotent lies in every minimal prime, and therefore the sum of two nilpotents lies in
every minimal prime too — which forces it to be nilpotent (this is `T_147`, `P_34 → P_33`).
Consequently the *same* uniform-exponent obstruction that refutes `MP_6` for `P_33` refutes it
here: the family `UT_{d+1}(𝔽₂)` of upper triangular matrix rings of growing size
(`DartLean/Slop/Products/PiUpperTriangular.lean`) has 2-primal factors, but in the product the two
square-zero tuples `a`, `b` have a non-nilpotent sum.

Each factor is 2-primal for a reason that needs no minimality at all: **every** prime two-sided
ideal `P` of `UT n K` is completely prime.  Indeed the strictly upper triangular matrices are the
kernel `J` of the diagonal homomorphism, and `J` is nilpotent (`J ^ n = 0`), so `J ⊆ P` by the
standard halving descent (`band_one_mem_of_isPrimeIdeal`: if every element of `Band (k+1)` is in
`P`, then for `y ∈ Band k` all the sandwiches `y * r * y` lie in `Band 2k ⊆ Band (k+1)`, hence in
`P`, hence `y ∈ P` by primeness).  Since `UT n K / J ≅ Kⁿ` is commutative, `a * r * b` and
`r * a * b` differ by an element of `J ⊆ P`, so `a * b ∈ P` already implies `a * R * b ⊆ P` and
primeness upgrades to complete primeness. -/

/-- **Every prime two-sided ideal of `UT m K` contains the strictly upper triangular matrices.**
The nilpotent ideal `Band 1` is swallowed by any prime, by descent on the band index: primeness
applied to `a = b = y` turns membership of all sandwiches `y * r * y ∈ Band 2k` into `y ∈ P`. -/
theorem band_one_mem_of_isPrimeIdeal {m : ℕ} (hm : 0 < m) {K : Type u} [CommRing K]
    {P : TwoSidedIdeal (UpperTri.UT m K)} (hP : IsPrimeIdeal P)
    {x : UpperTri.UT m K} (hx : UpperTri.Band 1 x.val) : x ∈ P := by
  have step : ∀ k : ℕ, 1 ≤ k →
      (∀ y : UpperTri.UT m K, UpperTri.Band (k + 1) y.val → y ∈ P) →
      ∀ y : UpperTri.UT m K, UpperTri.Band k y.val → y ∈ P := by
    intro k hk hQ y hy
    have hyry : ∀ r : UpperTri.UT m K, y * r * y ∈ P := by
      intro r
      refine hQ _ (UpperTri.Band.mono ?_ (by omega : k + 1 ≤ k + 0 + k))
      exact (hy.mul r.property).mul hy
    rcases hP.2 y y hyry with h | h <;> exact h
  have base : ∀ y : UpperTri.UT m K, UpperTri.Band m y.val → y ∈ P := by
    intro y hy
    have hy0 : y = 0 := Subtype.ext (UpperTri.eq_zero_of_band_self hy)
    rw [hy0]
    exact P.zero_mem
  have down : ∀ j : ℕ, (∀ y : UpperTri.UT m K, UpperTri.Band (j + 1) y.val → y ∈ P) →
      ∀ y : UpperTri.UT m K, UpperTri.Band 1 y.val → y ∈ P := by
    intro j
    induction j with
    | zero => exact id
    | succ k ih => exact fun h => ih (step (k + 1) (by omega) h)
  refine down (m - 1) (fun y hy => base y ?_) x hx
  rwa [show m - 1 + 1 = m from by omega] at hy

/-- **Upper triangular matrices over a commutative ring are 2-primal** — in fact every prime
two-sided ideal is completely prime, so minimality is never used. -/
theorem P_34_UT (m : ℕ) (hm : 0 < m) (K : Type u) [CommRing K] :
    P_34 (UpperTri.UT m K) := by
  intro P hP
  refine ⟨(asIdeal_ne_top_iff P).mpr hP.1.1, ?_⟩
  intro a b hab
  have hab' : a * b ∈ P := TwoSidedIdeal.mem_asIdeal.mp hab
  have hsand : ∀ r : UpperTri.UT m K, a * r * b ∈ P := by
    intro r
    have h1 : a * r * b - r * a * b ∈ P :=
      band_one_mem_of_isPrimeIdeal hm hP.1 (UpperTri.band_one_sub_comm a r b)
    have h2 : r * a * b ∈ P := by
      rw [mul_assoc]
      exact P.mul_mem_left r _ hab'
    simpa using P.add_mem h1 h2
  rcases hP.1.2 a b hsand with h | h
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr h)
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr h)

/-- **The product of the family is not 2-primal.**  `a` and `b` are nilpotent, so they lie in
every completely prime ideal; if all minimal primes were completely prime, `a + b` would lie in a
minimal prime avoiding it — the one produced from the m-system of its own powers, which exists
precisely because `a + b` is *not* nilpotent. -/
theorem not_P_34_UTProd : ¬ P_34 UpperTri.UTProd.{u} := by
  intro h
  obtain ⟨P, hP, hPx⟩ :=
    exists_isPrimeIdeal_of_not_isNilpotent UpperTri.not_isNilpotent_evenElt_add_oddElt.{u}
  obtain ⟨Q, hQmin, hQP⟩ := exists_isMinimalPrimeIdeal_le hP
  have hQc := h Q hQmin
  have ha := mem_of_isNilpotent hQc UpperTri.isNilpotent_evenElt.{u}
  have hb := mem_of_isNilpotent hQc UpperTri.isNilpotent_oddElt.{u}
  refine hPx 1 le_rfl ?_
  rw [pow_one]
  exact hQP (Q.add_mem ha hb)

/-! ### Subrings (`MP_3`) — **TRUE**

DART-unrecorded (`METAPROP_000003` has no record for `PROP_000034`).

2-primality is *not* an elementwise condition — it quantifies over the minimal prime ideals of the
ring, and a minimal prime of a subring `S ⊆ R` has no a priori relation to any prime of `R`.  It
is nevertheless subring-closed, and the m-system machinery of `DartLean/Slop/Radicals/MSystem.lean` proves
it in one clean move, with no radical theory and no "strongly nilpotent" detour.

The classical statement of the argument is `Nil_*(S) = N(S)`: a subring inherits its nilpotents
(`N(S) = N(R) ∩ S`), a *strongly* nilpotent element of `R` lying in `S` is strongly nilpotent in
`S` (any `S`-sandwich chain is an `R`-sandwich chain), and 2-primality is exactly
`Nil_* = N` (Shin, *Prime ideals and sheaf representation of a pseudo symmetric ring*,
Trans. AMS **184** (1973), Prop. 1.11; Marks, *A taxonomy of 2-primal rings*, J. Algebra **266**
(2003) 494–520, §2, where closure of the 2-primal class under subrings is recorded).

The proof below replaces all of that by the observation that **complete** primeness of a
two-sided ideal `P` says precisely that `Pᶜ` is closed under multiplication, so what has to be
shown is that `S ∖ Q` is multiplicatively closed for a minimal prime `Q` of `S`:

1. `M`, the image of `S ∖ Q` in `R`, is a `0`-free m-system of `R` — its connectors already live
   in `S ⊆ R` (`isMSystem_compl`), and `0 ∈ Q`.
2. So `exists_isPrimeIdeal_disjoint` + `exists_isMinimalPrimeIdeal_le` produce a **minimal** prime
   `P₀` of `R` disjoint from `M`, and 2-primality of `R` makes `P₀` completely prime.
3. Hence `N := {x : S | (x : R) ∉ P₀}` is multiplicatively closed, so it is an m-system (take the
   connector `1`), it avoids `0`, and it contains `S ∖ Q` by step 2.
4. `subset_compl_of_isMinimalPrimeIdeal` — the maximality of `S ∖ Q` among `0`-free m-systems,
   which is where minimality of `Q` is used and the only place it is used — forces `N ⊆ S ∖ Q`.
   Multiplicative closedness of `N` then transfers to `S ∖ Q`.

Note that steps 1–2 in fact prove `Q = P₀ ∩ S`: every minimal prime of a subring of a 2-primal
ring is the trace of a minimal prime of the big ring. -/

/-- **A subring of a 2-primal ring is 2-primal.**  DART-unrecorded (`METAPROP_000003` has no
record for `PROP_000034`).  See the section
docstring for the argument. -/
@[dart_metaproperty]
theorem MP_3_P_34 : MP_3 P_34 := by
  dsimp [MP_3, P_34, RingProperty.left]
  intro R _ S hR Q hQ
  -- Step 1: the complement of `Q`, pushed into `R`, is a `0`-free m-system of `R`.
  set M : Set R := {y : R | ∃ x : S, (x : R) = y ∧ x ∉ Q} with hMdef
  have hMsys : IsMSystem M := by
    rintro _ ⟨x₁, rfl, hx₁⟩ _ ⟨x₂, rfl, hx₂⟩
    obtain ⟨r, hr⟩ := isMSystem_compl hQ.1 x₁ hx₁ x₂ hx₂
    exact ⟨(r : R), x₁ * r * x₂, by push_cast; rfl, hr⟩
  have hM0 : (0 : R) ∉ M := by
    rintro ⟨x, hx, hxQ⟩
    exact hxQ (by rw [show x = 0 from Subtype.ext (by simpa using hx)]; exact Q.zero_mem)
  have hM1 : (1 : R) ∈ M :=
    ⟨1, by simp, fun h => hQ.1.1 ((TwoSidedIdeal.one_mem_iff Q).mp h)⟩
  -- Step 2: a *minimal* prime of `R` avoiding `M`; it is completely prime.
  obtain ⟨P, hP, hPM⟩ := exists_isPrimeIdeal_disjoint hMsys ⟨1, hM1⟩ hM0
  obtain ⟨P₀, hP₀, hP₀le⟩ := exists_isMinimalPrimeIdeal_le hP
  have hP₀M : ∀ y ∈ M, y ∉ P₀ := fun y hy hmem => hPM y hy (hP₀le hmem)
  have hcp : P₀.asIdeal.IsPrime := hR P₀ hP₀
  -- Step 3: the trace of `P₀`'s complement on `S` is a multiplicatively closed m-system.
  set N : Set S := {x : S | (x : R) ∉ P₀} with hNdef
  have hNmul : ∀ x y : S, x ∈ N → y ∈ N → x * y ∈ N := by
    intro x y hx hy hmem
    have hxy : (x : R) * (y : R) ∈ P₀.asIdeal := by
      rw [TwoSidedIdeal.mem_asIdeal]
      simpa using hmem
    rcases hcp.mem_or_mem hxy with h | h
    · exact hx (TwoSidedIdeal.mem_asIdeal.mp h)
    · exact hy (TwoSidedIdeal.mem_asIdeal.mp h)
  have hNsys : IsMSystem N := fun x hx y hy =>
    ⟨1, by simpa using hNmul x y hx hy⟩
  have hN0 : (0 : S) ∉ N := fun h => h (by simp)
  have hsub : {x : S | x ∉ Q} ⊆ N := fun x hx => hP₀M _ ⟨x, rfl, hx⟩
  -- Step 4: minimality of `Q` forces `N` back inside the complement of `Q`.
  have hNQ : N ⊆ {x : S | x ∉ Q} := subset_compl_of_isMinimalPrimeIdeal hQ hNsys hN0 hsub
  refine ⟨(asIdeal_ne_top_iff Q).mpr hQ.1.1, ?_⟩
  intro a b hab
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨ha, hb⟩ := hcon
  have ha' : a ∉ Q := fun h => ha (TwoSidedIdeal.mem_asIdeal.mpr h)
  have hb' : b ∉ Q := fun h => hb (TwoSidedIdeal.mem_asIdeal.mpr h)
  exact hNQ (hNmul a b (hsub ha') (hsub hb')) (TwoSidedIdeal.mem_asIdeal.mp hab)

/-- **The center.**  Already available as `MP_10_P_34` (proved above from commutativity of the
centre); `MP_10_of_MP_3 MP_3_P_34` is a second, independent route to the same statement. -/
example : MP_10 P_34 := MP_10_of_MP_3 MP_3_P_34

end DartLean
