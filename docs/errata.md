# Errata in the published literature

> [!WARNING]
> AI-generated text. The errata have mostly not been human-verified.

Errors in published theorems, proofs and constructions in ring theory, found while formalizing
results from the Database of Ring Theory (DaRT) in Lean 4.

## What counts as an erratum

An entry needs one of the following:

1. **A false statement.** A theorem, lemma, corollary or flat assertion of fact in the source is false. The
   entry gives a counterexample that satisfies the source's own definitions and standing hypotheses.
2. **A broken proof.** A specific step in the published proof is wrong or unjustified. The entry names
   the step and says why it fails, ideally with an instance where it fails. The statement may still be true.

The following are not errata and do not appear here:

- Remarks about what is known, open questions and conjectures.
- Claims that are only *unproved in the source*.
- Wrong page numbers, years or journal names, typos and OCR damage.

## Ground rules

- **The source's definitions apply.** Each term is read as the source defines it, together with its
  standing hypotheses and its left/right conventions. When the source defines nothing, the entry
  says which standard definition it uses. Where `dart-lean`'s definition differs, the entry says so.
- **Quotes are verbatim.** Each quote and locator (theorem number, page) was checked against the text
  of the edition named in the heading. If only a preprint was seen, the entry says so.
- **Check the published version.** Before filing or citing an entry, check the journal version, not the arXiv
  preprint. Published versions fix typos and can drop the defective result altogether. If it is unavailable,
  ask for it.
- **The verification status is explicit.** Each claim is marked as one of: *formalized in Lean*, with
  the declaration named and sorry-free unless stated otherwise; *informal, independently checked*,
  meaning the argument was checked by an LLM referee rather than by a human or a journal; or
  *informal*. Nothing here has been refereed by a journal unless a publication is cited.
- **Entries are self-contained.** The entry itself states every counterexample ring, with its
  construction and the key checks. The only references are published literature, DaRT identifiers
  (`RING_`, `PROP_`, `CITE_`, `ERR_`, `METAPROP_`) and declarations in `dart-lean`.
- **Downstream citations.** A later work whose only defect is that it cites or relies on an erroneous result is listed
  under that result's entry, in a `### Downstream citations` subsection, not as an entry of its own. A later work with a
  defect of its own gets its own entry, which cross-references the original.
- **Status words.** *false*: a counterexample to the statement is given. *gap*: a proof step fails and
  the statement is still open. *true, proof repaired*: the proof fails but a corrected proof is given.

## Entry format

Entries use these fields, as applicable, in this order:

```
## Author(s), *Title*, venue (year), pages, exact locator

- **Result / Claim:** the statement under audit, quoted, plus its DaRT relevance if any.
- **Status:** false / gap / true, proof repaired, plus what survives. The verification status.
- **Definitions:** the source's definitions of the key terms, if any differ from the obvious ones or
  from dart-lean's.
- **Defect:** the failing step or assertion and why it fails.
- **Counterexample:** the construction and the key checks (for false statements).
- **Repair:** a corrected statement or proof, or "none known".
- **Lean:** the declarations and files in dart-lean, or "none".
- **Published errata / prior reports:** errata, or later papers that flag the problem; "none known".
```

## P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, §2.10 (transfinite weak algorithm, pp. 171–175)

- **Result:** Theorem 2.10.3 (p. 174): "Let S be a conical rigid monoid with right ACC₁. Then the
  monoid algebra kS satisfies the right transfinite weak algorithm relative to the partial ordering
  by left divisibility, and hence is a right fir." DaRT cites the example that follows it
  (`CITE_000386`, pp. 174–175) for `RING_000120`: `PROP_000093` (fir) and `PROP_000088` (ACC on
  principal one-sided ideals) hold on the right and fail on the left. The same lemma, theorem and
  proof appear in *Free Rings and their Relations*, 2nd ed., LMS Monographs 19, Academic Press 1985,
  §2.10 (Lemma 10.2, Theorem 10.3, pp. 141–142).
- **Setting.** `S` is a conical, rigid (cancellative, with the left factors of each element forming a
  chain) monoid with right ACC₁. `w(s)` is the order type of the set of proper left divisors of `s`.
  (Cohn writes "{x ∈ S | x ≤ s}", but `w(1) = 0` forces the strict segment.) On `kS`,
  `w(Σ λₛ s) = max{w(s) | λₛ ≠ 0}`. Fix `u ∈ S`. The left transduction `a ↦ a*` is defined by
  `a = a*·u + (terms not ending in u)`. Cohn's example monoid (p. 174) is
  `S = ⟨y, xᵢ (i ∈ ℤ) | y xᵢ = x_{i−1}⟩`, with normal form `x_{i₁}⋯x_{i_r} yᵐ` and
  `w(x_{i₁}⋯x_{i_r} yᵐ) = ω·r + m`. In particular `w(y) = 1` and `w(x₀) = w(x₋₁) = ω`, since
  `x₋₁ = y x₀` and `1 + ω = ω`.
- **Status:** **true, proof repaired**, formalized in Lean. The gap (Defect 2) is that the side condition
  `w(aᵢcᵢ) ≤ w(a)` of definition (1) is never checked. It affects the literal claim that `kS` "satisfies the right
  transfinite weak algorithm". The right-fir conclusion, which is what DaRT uses, also follows by a routine variant
  of Cohn's text. Drop the side condition throughout: in the definition of dependence, in the construction of the
  basis `B` and in the proof of Theorem 2.10.1. The proof of 2.10.1 then still works: `B` generates by induction on
  degree, and the independence and IBN arguments need only display (2) there. Cohn's argument on p. 174 does
  establish (2).
- **Defect 1 (harmless slip).** Lemma 2.10.2(ii) (pp. 173–174) assumes only that `u` is one of the leading terms
  of `c`. In its proof, the step "`(bc)* = b + lower terms`" needs `u` to be maximal for right
  divisibility in `supp c`. Having maximal degree is not enough. Counterexample: `b = 1`,
  `c = x₀ + x₋₁`, `u = x₀`. Then `c = (1 + y)x₀`, so `(bc)* = 1 + y`, of degree 1, not
  `w(b) = 0`. The lemma's conclusion still holds. By (i), `(bc)* = b·c* + (terms of degree < w(b))`,
  and `w(b·c*) ≥ w(b)` by T.3, so `w((bc)*) ≥ w(b) > w(a*)`. In the main argument (p. 174), Cohn
  does choose `u` maximal for right divisibility among the leading terms of `bₙ`.
- **Defect 2 (unchecked side condition).** For `a` to be right `w`-dependent on `(aᵢ)` (definition (1), p. 171),
  we need both `w(a − Σ aᵢcᵢ) < w(a)` and `w(aᵢcᵢ) ≤ w(a)` for all `i`. The proof after Lemma 2.10.2 (p. 174)
  checks only the first condition, with coefficients `cᵢ = −λ⁻¹bᵢ*`, and concludes "this shows aₙ to be right
  w-dependent on a₁, …, aₙ₋₁". The second condition can fail. Take `a₁ = 1`, `a₂ = y`, `a₃ = y²` (degrees
  `0 < 1 < 2`, so the ordering is forced), and `b₁ = x₋₃ − x₋₂`, `b₂ = −x₋₂`, `b₃ = x₀`. Then `Σ aᵢbᵢ = 0` and
  `w(aᵢbᵢ) = ω` for all `i`. Cohn's recipe takes `u = x₀` and `λ = 1`, which gives `b₁* = y³ − y²`, `b₂* = −y²`,
  `b₃* = 1`. So `w(a₁b₁*) = w(a₂b₂*) = 3 > 2 = w(a₃)`. (`a₃ = a₂·y` is a valid dependence, but Cohn's coefficients
  do not give it.) The cause is structural. The bookkeeping only yields `w(aᵢcᵢ) + w(u) ≤ w(aₙ) + w(u)`, and ordinal
  addition cannot be cancelled on the right (`1 + ω = 0 + ω`).
- **Defect 3 (harmless slip).** On p. 175, the criterion "`x_{i₁}⋯x_{i_r}yᵐS ⊃ x_{j₁}⋯x_{j_s}yⁿS` if and only if
  `r ≤ s`, `i_ρ = j_ρ`, `m ≤ n`" is false. For example, `yS ⊋ x₀S`, since `x₀ = y x₁`, although `m = 1 > n = 0`. When
  `r < s`, no condition on `m, n` is needed. Right ACC₁ still holds.
- **Repair:** first prove that `w` is additive on `kS`: `w(ab) = w(a) + w(b)` (ordinal sum) for nonzero `a, b`. Cohn
  never states this, and it is stronger than T.3. Then use strong induction on `α = maxᵢ w(aᵢbᵢ)`. Suppose Cohn's
  coefficients violate the side condition. Then `(a₁, …, aₙ)` with the new coefficients `(bᵢ*)` is again a
  `w`-dependent family. Its maximum `β` satisfies `β < β + w(u) ≤ α`, since `w(u) > 0` (if `u = 1`, the side
  condition holds outright). Alternatively, induct on `n`: the terms `v` of `cᵢ` with `w(aᵢv) > w(aₙ)` form a
  dependence among `a₁, …, aₙ₋₁`. This also needs additivity. Choosing `u` maximal for right divisibility in
  `⋃ᵢ supp bᵢ` does **not** work. In the example, that `u` is `x₋₃`, and `b₁* = 1`, `b₂* = b₃* = 0`, so
  `Σ aᵢbᵢ* = 1` gives no dependence.
- **Lean:** `DartLean.Cohn.hasTransfiniteWeakAlgorithm_opDegree` and
  `DartLean.P_93_right_monoidAlgebra` (Theorem 2.10.3) in
  `DartLean/Slop/FreeAlgebra/TransfiniteWeakAlgorithm.lean`. Both are machine-checked and sorry-free.
  The additivity lemma is `DartLean.Cohn.adeg_mul`, and the repaired induction is
  `DartLean.Cohn.exists_dep_of_relation`. The counterexamples of Defects 1 and 2 are worked out in docstrings
  (`ltrans_eq_single_one_of_rightDvd_maximal` and the section "Steps 9–10"), not as Lean theorems.
- **Published errata:** none known. The right-fir conclusion does not depend on Defect 2 (see **Status**). Cohn's
  Notes to Ch. 2 (p. 185) also attribute to I. B. Kozhukhov, *Free
  left ideal semigroup rings*, Algebra i Logika 21(1) (1982) 37–59, the theorem that `kS` is a right
  fir whenever `S` is rigid with right ACC₁ and suitable conditions hold on its units. These
  conditions hold trivially for conical `S`.

## P. M. Cohn, *Quadratic Extensions of Skew Fields*, Proc. London Math. Soc. (3) 11 (1961), 531–556, §6

- **Result:** Theorem 6 (p. 547): "Given any commutative field F, there exists a quadratic extension K/k such that
  F is the centre of k (and K) and [K:k]_L > 2." Here `K/k` is an extension of skew fields, and quadratic means
  `[K:k]_R = 2`. DaRT cites the paper (`CITE_000676`) for `RING_000205`, the field `K`.
- **Status:** **true, proof repaired**, for the degree statement: over every commutative ground field `F` there is
  an extension of skew fields of right degree 2 and left degree greater than 2. The 1961 construction fails as
  written, and Cohn's later construction replaces it (see **Repair**). The later sources do not state the clause "F
  is the centre of k (and K)", so the repair does not cover it. The defect is formalized in Lean, sorry-free. The
  repair is informal: it rests on Cohn's published proofs, and the degree statements are not formalized.
- **Definitions:** the construction of pp. 543–546.
  - `A = F⟨a, b₀, b₁, …⟩` is the free algebra, and `S` is the endomorphism of `A` with `a ↦ −a`, `bᵢ ↦ bᵢ₊₁`.
  - `D` is the inner `S`-derivation `xD = xa − a·xS`.
  - Basic products are twisted: `[[v][w]] = [v][w] − [w][v]` if `w ≠ a`, and `[[v][w]] = [v]a − a[vS]` if `w = a`.
    The ascending products of basic products form a basis of `A`, the standard basis. Its elements are the
    standard monomials.
  - The grade `v` is defined in three steps. On a basic product, `v([u]) = l(u) − 1`, where `l(u)` is the length
    of `u`. On a standard monomial, `v` is the sum of the grades of the factors. On a general element, `v` is the
    minimum over the support. In particular `v(a) = 0`.
  - Cohn asserts (p. 545): "If Aₙ denotes the set of elements of grade ≥ n in A, then (Aₙ) is a filtration of A",
    that is, `AₘAₙ ⊆ Aₘ₊ₙ`. He describes the associated graded ring as the skew polynomial ring `F[U₁][a; S]`,
    with `ua = a·uS`, and concludes: "This shows incidentally that v is a valuation of A".
  - From this, Cohn's embedding theorem gives a valued field `V ⊇ A`. The fields `K`, `k` and `E` of §6 are
    defined as subfields of `V`.
- **Defect:** the grade is not a filtration.
  - Take the basic product `u = [[b₁b₀]b₀] = b₁b₀b₀ − 2b₀b₁b₀ + b₀b₀b₁`. Then `v(u) = 2` and `v(a) = 0`. The
    standard-basis expansion of `ua` contains the standard monomial `[b₁a]·b₁·b₁` with coefficient 1, and this
    monomial has grade `1 + 0 + 0 = 1`. So `v(ua) ≤ 1 < v(u) + v(a)`.
  - The failure does not depend on the conventions of the bracket. Take `x = [b₁b₀]`, of grade 1. The twisted
    Leibniz rule `(yz)D = y·zD + yD·zS` gives `xD = b₁[b₀a] + [b₁a]b₁ − b₀[b₁a] − [b₀a]b₂`. The class of `xD` in
    grade 1 is a nonzero element of `F[U₁]`. But the relation `x̄ā = ā·x̄S` in Cohn's graded ring would put `xD`
    in `A₂`.
  - So the paper's argument does not construct the valued field `V`, or its subfields `K`, `k` and `E`.
  - The defect lies in the pair (grade on the `a`-free part, `v(a) = 0`), not in the way the grade is extended to
    `A`. Let `C = F⟨bⱼDⁱ⟩`, and let `w` be any valuation on a ring containing `A` that agrees with Cohn's grade
    on `C`. Since `D` is the inner `S`-derivation given by `a`, `w(uD) ≥ w(u) + w(a)`. Hence `w(a) ≤ −1`.
  - More generally, let `xₙ = [[⋯[b₁b₀]b₀⋯]b₀]` (`n` letters). Then `v(xₙ) = n − 1` and `v(xₙD) = 1`, which
    forces `w(a) ≤ 2 − n` for every `n`. This general claim is checked by hand, and by computer for `n ≤ 6` only.
- **Repair:** use Cohn's later form of the construction: P. M. Cohn, *Skew Field Constructions*, LMS Lecture
  Notes 27, CUP 1977, §5.6, and P. M. Cohn, *Skew Fields*, CUP 1995, §5.9 (pp. 259–261) with `n = 2` and `ω = −1`.
  - *The construction.* Let `Λ` be a set and let `E = 𝔘(F⟨x_{λij}⟩)` be the free field on indeterminates indexed
    by `Λ × ℕ²`. For `|Λ| = 1` write `x_{ij}`. Define `α` and `δ` on `E` by `x_{ij}^α = (−1)ⁱ x_{i,j+1}` and
    `x_{ij}^δ = x_{i+1,j}`. Put `L = E(t; α, δ)` and `K = E(t²; α², δ²)`.
  - *Relation to 1961.* Take `|Λ| = 1`. Under `t = a` and `x_{ij} = bⱼDⁱ`, the algebra `A` becomes
    `F⟨x_{ij}⟩[t; α, δ]`, so `L` is the field intended in 1961. The extension `L/K` is Cohn 1961's own Theorem 5
    and Cor. 5.1 applied to `(E, α, δ)`.
  - *Right degree.* `[L:K]_R = 2` (*Skew Fields* Th. 3.5.4).
  - *Left degree, infinite `Λ`.* *Skew Fields* p. 261 proves `[L:K]_L ≥ |Λ|`. This is part of the proof of
    Th. 5.9.1: "Given any two cardinal numbers λ, μ of which at least one is infinite, both greater than 1, there is
    a field extension L/K of left degree λ and right degree μ, and of prescribed characteristic." With `μ = 2`,
    this gives an extension of right degree 2 and infinite left degree over any commutative ground field `F`.
    That proves the degree statement of Theorem 6.
  - *What Th. 5.9.1 does not give.* The theorem prescribes the characteristic only. Neither its statement nor the
    text of §5.9 says that `F` is the centre of `K` or of `L`. So the clause "F is the centre of k (and K)" of
    Theorem 6 is not recovered from *Skew Fields*.
  - *Left degree, `|Λ| = 1`.* *Skew Fields* p. 260 says that for `[L:K]_L > 2` "it is enough to prove that
    K^α ≠ K", and that this "can be done quite easily whatever Λ". No proof is printed for `|Λ| = 1`.
    Alternatively, argument (ii) of 1961, p. 547, still works when read inside `E`, using the valuation on `𝔘(C)`
    from A. I. Lichtman, *On universal fields of fractions for free algebras*, J. Algebra 231 (2000). This
    alternative is informal and has not been checked by a human.
  - *Open point.* Whether the left degree is infinite for `|Λ| = 1` is unsettled. Cohn: "It is almost certainly
    infinite, but this does not seem easy to show when |Λ| = 1" (*Skew Fields* pp. 260–261).
- **Lean:** all sorry-free. The declarations of the first two files are in the namespace
  `DartLean.R_205.Grade.Counterexample`.
  - `DartLean/Slop/Counterexamples/Issue204/GradeCounterexample.lean`: `cohnGrade₀_mul_lt` proves
    `v(ua) < v(u) + v(a)`, and `not_exists_addValuation_eq_cohnGrade₀` shows that no additive valuation equals the
    grade.
  - `DartLean/Slop/Counterexamples/Issue204/GradeNoExtension.lean`: `valuation_extending_cohnGrade_on_C_le` proves
    `w(a) ≤ −1` (the `n = 3` case). The general-`n` family is not formalized.
  - `DartLean/Slop/Rings/R_205/Def.lean`: builds `RING_000205` by the 1995 route with `|Λ| = 1`, as the field `L`.
    The degree statements `[L:K]_R = 2` and `[L:K]_L > 2` are not formalized.
- **Published errata / prior reports:** no published erratum is known. The defect is reported as dart_data
  issue #204.
  - *Skew Field Constructions* p. 28 says only "we shall achieve the same end more simply by using method 4 in 5.5
    below".
  - The Notes to *Skew Fields* Ch. 5 (p. 276) still describe the 1961 example as "a construction based on the
    embedding theorem of 2.6" of "infinite left degree".
  - P. M. Cohn, *On a class of binomial extensions*, Illinois J. Math. 10 (1966) 418–424, §4, reuses the same
    twisted grade and asserts that it is a filtration, so it has the same gap. Its Theorem 5.1 asserts, for a
    field `F` satisfying a root-of-unity condition, a skew field with centre `F` and a subfield of finite degree
    `n` on one side and infinite degree on the other. *Skew Fields* Th. 5.9.1 proves the degree statement of that
    theorem. It does not give the clause "with centre F".

## R. F. Damiano, *A right PCI ring is right Noetherian*, Proc. Amer. Math. Soc. 77 (1979), 11–14, Theorem 2

- **Result:** Theorem 2 (p. 14): "A right PCI ring R is left PCI if and only if R is left
  coherent." (A ring is *right PCI* if every proper cyclic right module, i.e. every cyclic right module `C` with
  `C ≇ R_R`, is injective; Cozzens–Faith, *Simple Noetherian Rings*, CUP 1975, Ch. 6.) Theorem 1 of the same
  paper (p. 11: a right PCI ring is semisimple or a simple right Noetherian, right hereditary, right Ore
  V-domain) is not affected, and it gives the "only if" direction. DaRT records the error as `ERR_000009`
  (error location `CITE_000214`).
- **Status:** the proof is **wrong**, and the "if" direction is **false**.
- **Defect.** The proof cites B. Stenström, *Rings of Quotients*, Springer 1975, XI Cor. 3.2, to say that
  `E(R_R)`, the maximal right quotient ring, is flat, and uses this flatness as a **right** `R`-module (with
  Levy's theorem) to conclude that `R` is Ore on the missing side; Cozzens–Faith 6.25, 6.26 and Theorem 1 then
  give left PCI. Stenström XI Cor. 3.2 reads "If A is right coherent and q is exact, then A_𝔉 is flat as a
  **left** A-module." So only left flatness is available. (The printed text says "R is right Ore"; a right PCI
  ring is already right Ore, and the step Cozzens–Faith 6.25 needs is left Ore.)
- **Said to be wrong in:**
  1. S. K. Jain, T. Y. Lam, A. Leroy, *Ore extensions and V-domains*,
     Contemp. Math. 480, Amer. Math. Soc. (2009), 249–261, Remark 6.3: "Damiano showed that a right PCI-domain R
     which is left coherent is a left PCI-domain ([D]). However his proof contains an error. He claims, by
     invoking a result in Stenstrom's book ([S] XI, Corollary 3.2) that the right maximal quotient ring of R is
     flat as right R-module. In fact the right maximal quotient ring is flat as a left R-module. This leads
     Damiano to the wrong conclusion that the right and left maximal quotient rings of R are isomorphic and R
     must be a left Ore domain." The remark continues: "Since a polynomial ring R = K[t; σ, δ] is always a
     semifir, it is both left and right coherent. If correct, Damiano's theorem would imply that if
     R = K[t; σ, δ] is a left Ore V-domain then it is also a right Ore domain. Consequently σ would be onto."
  2. S. K. Jain, A. K. Srivastava, *Rings determined by the properties of cyclic modules and duals: a survey-I*,
     preprint (2009), §2: "In [25], Damiano had proved that a right PCI ring R is left PCI if and only if R is
     left coherent. But this is incorrect (see e.g. Remark 6.3, [60])." Here [25] is Damiano and [60] is
     Jain–Lam–Leroy.
  Neither source gives a counterexample to the statement.
- **Counterexample to the statement.** Let `K` be the free field (Cohn's universal field of fractions) of
  `ℚ⟨Y⟩`, `Y = {y₀, y₁, …} ⊔ Z` countable. Let `σ` be the endomorphism of `K` induced by `yᵢ ↦ yᵢ₊₁` and the
  identity on `Z`, and `δ` a `σ`-derivation, both extended from `ℚ⟨Y⟩` to `K` through the homomorphism
  `y ↦ [[σ(y), δ(y)], [0, y]]` into upper-triangular `2 × 2` matrices over `K`. Then `y₀ ∉ σ(K)`. The values
  `δ(z)`, `z ∈ Z`, are chosen so that for all monic `f, g ∈ R = K[t; σ, δ]` (`t a = σ(a) t + δ(a)`) of positive
  degree, left multiplication by `g` is onto `R/Rf`. Then:
  - `R` is a principal left ideal domain (left division by monic polynomials), so every proper cyclic left
    module `R/Rf` is divisible, hence injective by Baer's criterion: `R` is **left PCI**.
  - `σ` is not onto: for `c ∉ σ(K)`, `tR ∩ ctR = 0`, so `R` is not right Ore; since `R` is countable, a
    Lawrence-type cardinality argument (`⊕ᵢ bⁱaR` is a free right ideal of countable rank, so an injective
    countable right module `E ≠ 0` would satisfy `|E^ℕ| ≤ |E|`) shows that no nonzero countable right module
    is injective. So `R` is **not right PCI** (and not right V).
  - `R` is a principal left ideal domain, hence a left fir (left Noetherian rings have IBN), hence a semifir
    (Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Thm 2.3.1: the `n`-fir condition is
    left–right symmetric). So every finitely generated right ideal is free of finite rank, hence finitely
    presented: `R` is **right coherent**. This is the semifir claim of Jain–Lam–Leroy, which holds for every
    `K[t; σ, δ]` over a division ring (Cohn 2006, Thm 1.3.2: `K[x; α, δ]` is a one-sided PID).

  Hence `S = Rᵒᵖ` is right PCI and left coherent but not left PCI, refuting the "if" direction of Theorem 2.
- **Lean:** formalized sorry-free in `dart-lean`: `DartLean.R_100115.exists_P_147_left_not_right` (a domain that
  is left PCI, not right PCI, not right V) and `DartLean.R_100115.not_forall_P_147_right_imp_left`, in
  `DartLean/Slop/Rings/R_100115/Properties.lean`; right coherence of every `K[t; σ, δ]` over a division ring is
  `OrePoly.P_87_right` (`DartLean/Slop/Rings/R_100115/OrePolyPCI.lean`, via `T_51`, `T_139`, `T_141`, `T_60`).
- **Published errata:** none by Damiano known.

## W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158, CUP 2003, Example 6.6 (pp. 133–134)

- **Result:** Example 6.6 ("Clark Example"): for a discrete valuation ring `D` with field of fractions `Q`,
  the trivial extension `R = D ⋉ V`, `V = Q/D`, is local with simple essential socle, P-injective and simple
  injective, "but not self-injective". The book explicitly allows "`D = ℤ_(p)`, with `p` a prime, or
  `D = F[[x]]`, with `F` any field". DaRT cites the example (`CITE_000086`) for `RING_000054`
  (`D = ℤ_(2)`).
- **Status:** the non-self-injectivity claim is **false for complete `D`** such as `F[[x]]`, and true for
  non-complete `D` such as `ℤ_(p)`. The published proof is wrong in both cases. The other claims of the example
  (ideal lattice, P-injective, simple injective) are correct.
- **Defect.** With `v_m = p^{−m} + D`, the witness is `γ : V → R`, `γ(0 + d·v_m) = 0 + d·v_{m−1}`, and the
  book asserts that "`γ = c·` is impossible for `c ∈ R`". But `v_{m−1} = p·v_m`, so `γ` is multiplication by
  `c = (p, 0)`. Nothing in the proof refutes self-injectivity for any `D`.
- **What is true.** By Baer's criterion only the non-principal ideal `V` matters: maps from principal ideals
  extend because every ideal is an annihilator (`R` is P-injective). An `R`-linear map `V → R` has divisible
  image, so it lands in `V` and is some `μ ∈ End_D(Q/D) = D̂` (Matlis), the completion; it extends to `R` iff
  `μ` is multiplication by an element of `D`. So `R` is self-injective iff `D` is complete. For `D = ℤ_(p)`,
  multiplication by a `p`-adic integer outside `ℤ_(p)` does not extend.
- **Downstream in the book.** Example 6.21 (p. 144: right simple injectivity is not a Morita invariant, via
  `M₂(R)`) uses "not self-injective", so its proof is valid only for non-complete `D` (e.g. `ℤ_(p)`). The
  remarks after Theorems 6.39 and 6.44 use only "not QF" and "no ACC on annihilators", which hold for every `D`.
- **Lean (`dart-lean`, sorry-free):** complete case: `DartLean.R_122.P_80_left` in
  `DartLean/Slop/Rings/R_122/P_78.lean` — `RING_000122 = T(ℤ₂, ℚ₂/ℤ₂)` is self-injective. Non-complete case:
  `DartLean.R_54.not_baer` in `DartLean/Slop/Rings/R_54/NotBaer.lean` — Baer's criterion fails for
  `RING_000054 = T(ℤ_(2), ℚ/ℤ_(2))`, via the map `(0, v) ↦ (0, βv)` for a 2-adic integer `β ∉ ℤ_(2)`; so
  `RING_000054` is not self-injective.
- **Origin of the error: introduced by Nicholson–Yousif, not by Clark.** The example is from J. Clark, *On a
  question of Faith in commutative endomorphism rings*, Proc. Amer. Math. Soc. 98 (1986), 196–198, credited in
  the book's Notes to Ch. 6 (p. 162). Clark's version is correct: "assume that `A` is not complete, for example
  `A` can be taken to be countable" (p. 196); his non-extendable map is multiplication on `M = K/A` by some
  `b ∈ Â ∖ A` (p. 197), which is the argument above. The book dropped the non-completeness hypothesis, offered
  `F[[x]]` as an example, and replaced Clark's witness by `γ`.
- **Published errata:** none known. The underlying fact is published: C. Faith, *Self-injective rings*, Proc.
  Amer. Math. Soc. 77 (1979), 157–164, Theorem 4C (p. 161): for `B` Noetherian local and `E = E(B/rad B)`, the
  trivial extension `(B, E)` is injective iff `B` is complete (and then PF). For a DVR `D`, `Q/D = E(D/𝔪)`.
  DaRT records the error as `ERR_000011` (error location `CITE_000086`, corrected by Faith Thm 4C,
  `CITE_000707`).

## Y. C. Jeon, N. K. Kim and Y. Lee, *On fully idempotent rings*, Bull. Korean Math. Soc. 47 (2010), 715–726, Proposition 3.2(1), p. 724

- **Result:** Proposition 3.2(1): for rings `Rᵢ` (`i ∈ I`), `∏ᵢRᵢ` is fully idempotent if and only
  if every `Rᵢ` is. The paper's rings have identity, and "fully idempotent" means every factor ring
  is semiprime (equivalently `I² = I` for every ideal `I`, equivalently `a ∈ (RaR)²` for every `a`;
  their Lemma 1.2). For an arbitrary index set this is `METAPROP_000006` for `PROP_000016` (fully
  semiprime: every proper ideal is semiprime, the same class), a cell DaRT leaves blank.
- **Status:** the proof is **wrong**, and the statement is **false** for infinite products. The
  finite case is true (`MP_5_P_16`), and the "only if" direction is true for any index set.
- **Defect.** The proof of the "if" direction (every `Rᵢ` fully idempotent ⟹ `∏ᵢRᵢ` fully
  idempotent) reads `a ∈ ∏ᵢ(RᵢaᵢRᵢ)² = (RaR)²` for `R = ∏ᵢRᵢ` and `a = (aᵢ)`. The inclusion it uses,
  `∏ᵢ(RᵢaᵢRᵢ)² ⊆ (RaR)²`, is false. An element of `(RaR)²` is a finite sum
  `∑_{k<n} uₖ·a·rₖ·a·vₖ` of *sandwiches*, with one `n` for all coordinates at once, whereas an element
  of `∏ᵢ(RᵢaᵢRᵢ)²` may need unboundedly many sandwiches as `i` varies. Counterexample:
  `Rᵢ = Mᵢ₊₁(ℚ)`, `aᵢ = E₀₀`. Each `Rᵢ` is simple, so `1 ∈ ∏ᵢ(RᵢaᵢRᵢ)²`. But a sum of `n` sandwiches
  through `E₀₀` has rank `≤ n` in every coordinate, while `1` has rank `i + 1` in coordinate `i`, so
  `1 ∉ (RaR)²`. This family does not refute the proposition, since `∏ᵢMᵢ₊₁(ℚ)` is von Neumann
  regular (there one sandwich always suffices: `a = a·x·a·x·a` if `a = axa`).
- **The statement is false, not just the proof.**
  - *Reduction.* The class of fully idempotent rings is closed under arbitrary products if and only
    if there is an absolute bound `N` such that, in every fully idempotent ring, every `a` is a sum
    of `N` sandwiches `u·a·r·a·v`. (If such `N` exists, write each coordinate with `N` sandwiches and
    assemble. Conversely, if `aₙ ∈ Rₙ` needs more than `n` sandwiches, then `(aₙ)ₙ ∈ ∏ₙRₙ` is not a
    sum of any finite number of sandwiches.) So one fully idempotent ring with elements of unbounded
    sandwich length is enough.
  - *The ring `B`.* `B` is the direct limit of `Lvl n = ∏_{s=0}^{n} M_{Dₙ}(ℚ)` (all `n + 1` summands
    of the same size `Dₙ`). Summand `0` is the *reservoir*, summands `1, …, n` are *towers*. With
    `Lₙ = (n+1)·2^{n+5}` and `Cₙ = Lₙ + n + 1`, the unital embedding `Lvl n → Lvl (n+1)` is
    block-diagonal with `Cₙ` blocks in each summand (so `D_{n+1} = Dₙ Cₙ`): the new reservoir gets
    `Lₙ` copies of the old reservoir followed by one copy of each old summand `0, …, n`; an old tower
    `s` gets `Lₙ` copies of itself followed by `n + 1` copies of the reservoir; the new tower `n + 1`
    gets `Cₙ` copies of the reservoir. Every summand reaches the reservoir in one step and every
    summand contains the reservoir one step later, so `B` is a simple (locally matricial)
    `ℚ`-algebra.
  - *The idempotents.* All elements below are diagonal `0/1` matrices. `q₀ = 0`. At level `J ≥ 1`,
    `q_J` is the diagonal projection onto the positions of the new tower `J` that lie in the first
    `⌊C_{J−1}/2⌋` blocks and whose reservoir source position is not used by any earlier `qⱼ`. The
    `qⱼ` are pairwise orthogonal idempotents of `B`. Tracking normalized ranks: the earlier
    idempotents never use more than `1/16` of the reservoir, `q_J` keeps at least `465/1024 − 1/32`
    of tower `J` at every later level, and the tail `∑_{j₀ ≤ j < J} qⱼ` occupies at most
    `2^{−(m+4)}` of tower `J`. Hence (*rank certificate*) for every `m` there is `j₀` such that for
    all `J > j₀` and all levels `n ≥ J`, `m · rank(∑_{j₀≤j<J} qⱼ) < rank(q_J)` in tower `J`.
  - *The ring `B((t))`* `= HahnSeries ℤ B`, Laurent series with coefficients in `B` and central `t`.
    It is simple (Laurent series over a simple ring), hence fully idempotent.
  - *Lower bound.* Fix `N`, take `j₀` from the certificate with `m = 2N`, and
    `a = ∑_{i≥0} q_{j₀+i} tⁱ`. Suppose `a = ∑_{k<N} xₖ a rₖ a zₖ`. Put `P = q_{j₀} + ⋯ + q_{J−1}`
    (commutes with `a`) and `q = q_J`, so `q a q = t^{J−j₀} q` and `a − aP` has `t`-order
    `≥ J − j₀`. In each sandwich the part with both copies of `a` replaced by `a − aP` has order
    `≥ 2(J − j₀) − D`, where `D` bounds the orders of the `xₖ, rₖ, zₖ`; for `J` large this exceeds
    `J − j₀`. Multiplying by `q` on both sides and inverting a unit `1 − s` with `s` of positive
    order then writes `q_J` as a sum of `2N` terms `α·P·β` in `B((t))` (a valuation analogue of a
    Banach-algebra estimate). Truncating `α, β` to finitely many coefficients and correcting by
    another unit pushes this decomposition down to `(Lvl n)((t))` for some finite level `n`, i.e. to
    matrices over the field `ℚ((t))`. There it gives `rank(q_J) ≤ 2N · rank(P)` in tower `J`,
    contradicting the certificate. So `a` is not a sum of `N` sandwiches, and `∏_ℕ B((t))` is not
    fully idempotent.
  - No published version of this construction is known to us. It cannot be replaced by a simpler
    family: sandwich length is bounded by `1` in von Neumann regular rings, by `2` in the Weyl
    algebras `Aₙ(k)`, char `0` (J. T. Stafford, *Module structure of Weyl algebras*, J. London
    Math. Soc. (2) 18 (1978) 429–442, Cor. 3.2(b)), and by `Kdim R + udim R` in every simple left
    Noetherian ring (J. T. Stafford, *Stable structure of noncommutative Noetherian rings II*,
    J. Algebra 52 (1978), Thm 5.5).
- **Lean (sorry-free):** `not_MP_6_P_16` in
  `DartLean/Slop/RingProperties/P_16/MetaRefutations.lean` (arbitrary products of fully semiprime
  rings need not be fully semiprime). The reduction is `MP_6_P_16_iff_uniformSandwichBound` in
  `DartLean/Slop/RingProperties/P_16/Meta.lean`; the ring `B` and the rank certificate
  (`rank_certificate`) are in `DartLean/Slop/Rings/R_100255/BratteliTowers.lean`; the lower bound is
  `R_100255.exists_not_sandwichLen` in `DartLean/Slop/Rings/R_100255/Def.lean` (using
  `DartLean/Slop/Valuation/HahnSandwich.lean`, `DartLean/Slop/Matrix/HahnMatrixRank.lean`, and
  `HahnTruncation.lean` and `SandwichNormLowerBound.lean` in `DartLean/Slop/Rings/R_100255/`). The finite case is `MP_5_P_16`
  (`DartLean/Slop/RingProperties/P_16/Meta.lean`).
- **Said to be unclear in:** B. J. Gardner, *Radical classes closed under products*, An. Şt. Univ.
  Ovidius Constanţa 21(3) (2013) 103–132, p. 107. His table lists hereditarily idempotent (= fully
  idempotent) rings as product-closed "Yes(?) (Jeon, Kim, Lee [53])", and he writes "It is claimed
  in [53] that products of hereditarily idempotent rings are hereditarily idempotent, but this is
  unclear." He does not refute it. His counterexample for the weaker class of idempotent rings
  (`R² = R`), from G. M. Bergman and N. Nahlus, *Homomorphisms on infinite direct product algebras,
  especially Lie algebras*, J. Algebra (2011), arXiv:0910.5181, Lemma 31, is the same rank
  obstruction as the counterexample to the inclusion above.
- **Published errata:** none known.

## A. A. Tuganbaev, *Rings Close to Regular*, Mathematics and Its Applications 545, Kluwer 2002, §23, p. 188 (finite products of π-regular rings)

- **Claim:** the paragraph just before Thm 23.2: "It is directly verified that every factor ring of
  a finite direct product of strongly π-regular (resp. π-regular) rings is a strongly π-regular
  (resp. π-regular) ring." No argument is given. In Ex. 23.3 the proof of the ⟸ direction of (2)
  ("is similar to the proof of (1)") needs it: the eventually-constant-sequence ring `R` is
  π-regular if `A` and `B` are, because each element lies in a unital subring `≅ Aᵏ × B`. Here
  π-regular means: for every `a` there are `b` and `n ≥ 1` with `aⁿ = aⁿbaⁿ`; strongly π-regular
  means: for every `a`, `aⁿ ∈ aⁿ⁺¹A` for some `n ≥ 1` (Lemma 23.1).
- **Status:** the strongly π-regular half is **true** (`MP_5_P_45`). The π-regular half is **false**:
  there are π-regular rings `R`, `S` with `R × S` not π-regular (`not_MP_5_P_46`).
- **Defect.** The obvious verification raises each coordinate's exponent to a common one. That
  works for strongly π-regular rings, where `{n : aⁿ ∈ aⁿ⁺¹R}` is upward closed. For π-regular rings
  `A(a) = {n ≥ 1 : aⁿ ∈ aⁿRaⁿ}` is **not** upward closed, even in finite rings. H.-P. Yu, *On
  strongly π-regular rings of stable range one*, Bull. Austral. Math. Soc. 51 (1995) 433–437, p. 437,
  takes `a = [[0,1],[0,x]] ∈ M₂(F[x]/(x²))` and shows that `a` is regular and `a²` is not; since
  `a³ = 0`, `A(a) = ℕ⁺∖{2}`. For a product, `(a,b)ⁿ` is regular only when one `n` lies in both
  `A(a)` and `A(b)`. π-regularity only says that `A(a)` meets every `kℕ⁺` (apply it to `aᵏ`), and two
  such sets can be disjoint.
- **Repair:** none for π-regular rings in general. The product `R × S` is π-regular whenever one
  factor has `A(a)` cofinite for every `a` (e.g. it is strongly π-regular: then `aᵐ` is regular for
  all large `m`). This covers abelian, bounded-index and PI π-regular rings, which are strongly
  π-regular (P. Danchev and J. Šter, *Generalizing π-regular rings*, Taiwanese J. Math. 19(6) (2015)
  1577–1592, Prop. 3.8 and the introduction, citing Azumaya). The proof of Ex. 23.3(2) ⟸ is valid
  under such hypotheses. Whether Ex. 23.3(2) ⟸ itself fails is not settled here.
- **Counterexample** (new; no published version known to us). Work over `K = 𝔽₂`.
  - *Blocks.* For `k ≥ 1` let `χₖ = t^{k−deg Lₖ}·Lₖ` (monic, degree `k`), where `Lₖ ∈ K[t]` is monic,
    `4·deg Lₖ ≤ k`, and every power of every fixed nonzero polynomial divides `Lₖ` for all large
    `k`. Let `Vₖ = K[t]/(χₖ)`, with basis `1, t, …, t^{k−1}`.
  - *The ring `Q`.* In `∏ₖ End_K(Vₖ)`, let `m_g` be multiplication by `g` (mod `χₖ`) and
    `D_g = ⌊·/g⌋` (Euclidean quotient of the degree-`< k` representative) in every block. `Q` is
    the subring generated by all `m_g`, `D_g` (`g ≠ 0`) plus the ideal `⊕ₖ End_K(Vₖ)` of
    finitely supported families. `Q` is countable and **von Neumann regular**: modulo the "small"
    families every element is congruent to some `m_h D_g` and the quotient is a homomorphic image of
    `K(t)`; small elements are regular modulo `⊕ₖ End(Vₖ)`; Goodearl's lemma (K. R. Goodearl,
    *Von Neumann Regular Rings*, Lemma 1.3) assembles these.
  - *The triangular ring.* Let `μ_φ(f)` be the coefficient of `t^{k−1}` in `φ·f mod χₖ`,
    `ξₖ = t^{h−deg Lₖ}Lₖ` with `h = ⌊k/2⌋`, `ψₖ = t^{k−1−h−deg Lₖ}Lₖ`, and `x = (ξₖ ⊗ μ_{ψₖ})ₖ`
    (rank one in each block). Let `M = QxQ` (additive span of `q x q'`) and
    `T = {[[s, m],[0, t]] : s, t ∈ Q, m ∈ M} ⊆ ∏ₖ M₂(End_K Vₖ)`. For `S ⊆ ℕ` let `T_S` be the image
    of `T` under restriction to the blocks in `S`.
  - *Blockwise criterion.* For `y = [[s, m],[0, t]]`, `yⁿ = [[sⁿ, Dₙ],[0, tⁿ]]` with
    `Dₙ = ∑_{i<n} sⁱ m t^{n−1−i}`. Call `(y, n)` *good in block k* if `Dₙ(ker tⁿ) ⊆ im sⁿ` there.
    Since `Q` is regular, `yⁿ` is regular in `T_S` iff `(y, n)` is good in every block of `S`.
    Every `(y, n)` with `n ≥ 2k` is good in block `k` (Fitting's lemma on `Vₖ ⊕ Vₖ`).
  - *Bad element.* `y* = [[N, x],[0, N]]` with `N = D_t`: in block `k`, `Nᵏ = 0` while
    `Dₖ = 1 ⊗ μ₁ ≠ 0` (only the term `i = ⌊k/2⌋` survives), so `(y*, k)` is not good in block `k`.
  - *Germ lemma.* Every `q ∈ Q` has a symbol `σ(q) ∈ K(t)` (`m_g ↦ g`, `D_g ↦ 1/g`, finitely
    supported ↦ `0`): for each `ρ ∈ K(t)`, eventually `q(ρξₖ) = σ(q)ρξₖ` and
    `μ_{ρψₖ} ∘ q = μ_{σ(q)ρψₖ}`. From this, for every `y ∈ T` and every `n ≥ 2`, `(y, n)` is good in
    all sufficiently large blocks.
  - *Diagonalization.* Enumerate `T = {y₀, y₁, …}` and choose `1 = L₀ < L₁ < ⋯` such that for all
    `i ≤ j + 1`, every `(yᵢ, n)` with `2 ≤ n ≤ 2Lⱼ` is good in all blocks `≥ L_{j+1}`. Let `S₁`
    (`S₂`) be the union of the intervals `[Lⱼ, L_{j+1})` with `j` even (odd). Each `T_{S_r}` is
    π-regular: given `yᵢ`, pick `j ≥ i` with `[Lⱼ, L_{j+1}) ⊄ S_r` and `n = 2Lⱼ`; blocks `< Lⱼ` are
    good by Fitting and blocks `≥ L_{j+1}` by the choice of `L_{j+1}`. But `(y*|S₁, y*|S₂)` is not
    π-regular in `T_{S₁} × T_{S₂}`: for any `n ≥ 1`, block `n` lies in `S₁` or `S₂` and `(y*, n)` is
    bad there.
- **Lean (sorry-free):** `MP_5_P_45` in `DartLean/Slop/RingProperties/P_45/Meta.lean` (finite
  products of strongly π-regular rings are strongly π-regular); the refutation `not_MP_5_P_46` in
  `DartLean/Slop/RingProperties/P_46/MetaRefutations.lean` (a product of two π-regular rings need
  not be π-regular), with the model in `DartLean/Slop/Rings/R_100257/` (regularity of `Q`:
  `ChiData.isVonNeumannRegular_Q` in `Regular.lean`) and the diagonalization in
  `DartLean/Slop/Products/PiRegularDiagonal.lean` (`Hyp.exists_split`).
- **Published errata:** none known.

### Downstream citations

Both papers cite this book for the expectation that a finite product of π-regular rings need not be π-regular.
That expectation is correct (`not_MP_5_P_46`), but the book asserts the opposite.

- **P. Danchev and J. Šter, *Generalizing π-regular rings*, Taiwanese J. Math. 19(6) (2015) 1577–1592, Ex. 3.3(2),
  p. 1582:** whether a finite product of π-regular rings is π-regular is "not known to the authors", "but it seems that
  in general this is not the case (see [38])". [38] is this book.
- **P. V. Danchev, *A symmetric generalization of π-regular rings*, Ricerche Mat. 73(1) (2024) 179–190, §3
  (preprint: arXiv:1912.02579, same sentence):** "it cannot be expected that these finite direct products will be again
  (strongly) π-regular even in the case of two direct components – see, e.g., [32]". [32] is this book. The aside also extends the claim to
  strongly π-regular rings, where it is false: a finite product of strongly π-regular rings is strongly π-regular
  (`MP_5_P_45`; raise each coordinate's exponent to the maximum).

## C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88, CUP 1984, Theorems 4.6 and 4.15 (one-sided case)

- **Result:** Thm 4.6 (p. 4.6) says that the following are equivalent for a ring `R`: (4.6.1) `R` is a Noetherian prime
  right FPF ring; (4.6.2) `R` is a bounded Dedekind prime ring; (4.6.3) `R` is a Noetherian prime left FPF ring.
  Thm 4.15 (p. 4.11) repeats this: "4.15.1 R is a Noetherian prime right (left) FPF ring" ⟺ "4.15.2 R is a bounded
  Dedekind prime ring". The introduction to Chapter 2 (p. 2.2) says the same: "two-sided FPF Noetherian prime rings are
  hereditary, as are Noetherian prime one-sided FPF rings, a result proved in Chapter 4".
- **Status:** **gap** in the one-sided implication 4.6.1 ⟹ 4.6.2, and likewise in 4.15.1 ⟹ 4.15.2 when FPF is assumed
  on one side only. One step of the printed proof is unjustified. A separate proof is verified in Lean as `noetherianPrime_hereditary_leftFPF` and
  `noetherianPrime_hereditary_rightFPF`, giving heredity and FPF on both sides. The companion theorem
  `nonzero_ideal_invertible_of_noetherian_prime_rightFPF` verifies invertibility of every nonzero two-sided
  ideal in the classical quotient. Faith–Page 1.3B then gives boundedness on both sides (left: `isLeftBounded_of_leftFPF`).
  The analysis of the printed defect is informal and independently checked.
- **Definitions:** a ring is right FPF if every finitely generated faithful right module is a generator of mod-`R`
  (Def. 1.1B); left FPF is the same condition for left modules. Below, `R` is a Noetherian prime ring, `Q` is its
  classical quotient ring, and for a nonzero ideal `I` of `R`:
  - `I' = {q ∈ Q : Iq ⊆ R}`;
  - `O_l(I) = {q ∈ Q : qI ⊆ I}`, which equals `End(I_R)`.
- **Defect:** assume 4.6.1. The proof of 4.6 must show that `II' = R` for every nonzero ideal `I`. It puts
  `S = End(I_R)` and concludes "by 4.4 and 4.5 S = R".
  - *Thm 4.4 does not apply to `S`.* Thm 4.4 (p. 4.6) reads "If R is a right Noetherian prime right FPF ring, R is a
    maximal right order in Q." Its proof shows the following: if `R ⊆ S ⊆ Q` and `dS ⊆ R` for a regular element `d`,
    then `S = R`. That is correct. But the overring `S = O_l(I)` satisfies only `O_l(I)c ⊆ R` for a regular `c ∈ I`.
    This is the same condition on the other side. Nothing in the proof gives a regular `d` with `dO_l(I) ⊆ R`. Such a
    `d` exists if `R` is left bounded, that is, if `Rc` contains a nonzero ideal. Right FPF gives only right
    boundedness (the book's "1.13B", which is Prop. 1.3B).
  - *Prop. 4.5 is not the gap.* Prop. 4.5 (p. 4.6) says that `End(I_R)` is a finitely generated left `R`-module. Its
    proof writes `I = Σ Rxᵢ` with left generators `xᵢ` and assigns a matrix to a right-linear map `f ∈ End(I_R)`. This
    does not define an injective map into `Mₙ(R)`. The conclusion of 4.5 is still true here: `O_l(I) ⊆ Rc⁻¹`, so
    `O_l(I)` is a submodule of a cyclic left module over a left Noetherian ring.
  - *Lenagan's theorem comes too late.* The proof obtains left boundedness only in its last line: "by 1.13B R is right
    bounded and by 4.2 left bounded". That uses Lenagan's Thm 4.2B, which needs the invertibility of ideals that the
    step in question is meant to prove. So 4.2B cannot supply the left boundedness that the step needs.
  - *The tools of Chapter 3 do not apply.* 3.21.1 needs FPF on the other side. 3.21.2, 3.23.2 and 3.23.3 need `I` to
    generate both mod-`R` and `R`-mod. The book's own proof of 4.24 obtains Dedekind only "In case the assumptions are
    placed on both sides".
  - *Literature checked for an independent proof.*
    - T. G. Faticoni, *FPF rings I: The Noetherian case*, Comm. Algebra 13 (1985) 2119–2136, assumes FPF on both sides
      (Thm 1.6, Cor 1.7, Thm 2.4). Its one-sided Cor 2.2 (left Noetherian, right FPF, right order in a QF ring) gives
      only right essential boundedness.
    - The introduction to Chapter 5 of the book (p. 5.1) says "It is not known if one sided FPF and Noetherian is
      enough to achieve a splitting into a product of Dedekind domains and Quasi Frobenius rings" (the non-prime case).
    - C. Faith, *Rings and Things and a Fine Array of Twentieth Century Associative Algebra*, AMS 1999, Thm 5.48,
      states the Noetherian splitting without naming a side.
- **Repair:** the statement needs no extra hypothesis; replace the printed proof of the one-sided case by the proof
  of `noetherianPrime_hereditary_leftFPF`, which gets left boundedness only after heredity and left FPF.
- **Lean:** all of the following are sorry-free.
  - `noetherianPrime_hereditary_leftFPF` and `nonzero_ideal_invertible_of_noetherian_prime_rightFPF`
    (`DartLean/Slop/FPF/FPFNoetherianPrimeHereditary.lean`): the one-sided case, as in the Status above.
  - `DartLean.FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime`
    (`DartLean/Slop/FPF/FPFNoetherianPrimeInvertible.lean`): the two-sided case, a prime ring that is FPF on both
    sides and Noetherian on both sides is hereditary on both sides (generalized to semiprime in `T_100549`).
  - Lenagan's step is in `DartLean/Slop/ChainConditions/InvertibleIdealLenagan.lean`.
- **Published errata / prior reports:** none known. Faticoni 1985, T. G. Faticoni, *Localization in finite-dimensional
  FPF rings*, Pacific J. Math. 134 (1988) 79–99, and Faith 1999 do not mention the gap.

## G. Baccella, *On flat factor rings and fully right idempotent rings*, Ann. Univ. Ferrara Sez. VII (N.S.) 26 (1980) 125–141, Lemma 4.3 and Thm 4.5

- **Result:** Lemma 4.3 (p. 139): "A prime fully idempotent ring is right and left nonsingular." Here *fully idempotent*
  is Courter's notion (every two-sided ideal is idempotent, p. 135), which every fully right idempotent ring satisfies.
  Thm 4.5 (p. 140): for a ring R, (a) R is fully right idempotent and has finite right (resp. left) dimension;
  (b) R is a fully right idempotent right (resp. left) Goldie ring; (c) R is isomorphic to a direct product of finitely
  many simple right (resp. left) Goldie rings — are equivalent. The proof of (a) ⟹ (b) goes through Lemma 4.4, whose proof
  uses Lemma 4.3.
- **Status:** Lemma 4.3 is **false**. M. Medina-Bárcenas and A. Ç. Özcan, *Primitive submodules, co-semisimple and regular
  modules*, Taiwanese J. Math. 22 (2018) 545–565, Remark 5.17, gave a counterexample: Bergman's prime uniform ring
  (A. W. Chatters, C. R. Hajarnavis, *Rings with Chain Conditions*, Pitman 1980, Ex. 1.36). They left open the case Baccella's
  later papers use, "a prime right V-ring is right nonsingular" ("we do not have a proof or a counterexample"). B. Davvaz,
  Z. Nazemian, A. K. Srivastava, J. Algebra Appl. 18 (2019) 1950032, §3, also note that Lemma 4.3 is wrong, with the same
  example, and pose that case as Question 3. That case is also false (ring A below). Bergman's ring is neither fully right nor fully left idempotent: for a basis element t ≠ 1 of
  its ideal U, every product g·t·h (g, h basis elements) is > 1 in the order used there, so t ∉ tRtR and t ∉ RtRt. So it
  does not refute Thm 4.5. **Thm 4.5 (a) ⟹ (b) and (a) ⟹ (c), right version, are false** (ring B below). The left
  versions are true (see Repair).
- **Counterexamples.** Both rings are opposites of skew monoid rings R = F ∗ M = ⊕_{m∈M} F·m, with m·f = m(f)·m:
  - M = S₀ ∪ {1}, where S₀ is a countable semigroup of injective, non-surjective maps X → X of a countable set X, composed
    right to left. S₀ is left simple (for m, m′ ∈ S₀ some n ∈ S₀ has nm = m′), and every finite E ⊆ S₀ has a common left
    identity in S₀. Then U = ⊕_{m∈S₀} F·m is an ideal with R/U ≅ F, and U = Rm for every m ∈ S₀.
  - F is a field on which M acts faithfully by injective ring endomorphisms. Start from k(X) (m acts by x ↦ m(x)) and take the
    union F_∞ of an ω₁-chain of M-field extensions. Each step adjoins solutions of all countable consistent linear systems
    D_i·g = c_i over F ∗ M. This makes the left module F_∞ injective (Baer's criterion, since left ideals are countably
    generated) and the annihilator of every left ideal L ⊉ U nonzero.
  - Then **R is prime and left primitive**: F_∞ is a faithful simple left module. **R is a left V-ring**: its simple left
    modules are F_∞ and R/U. F_∞ is injective by construction. R/U is injective because every x ∈ U has a left unit w ∈ U
    (wx = x). **Its ideals are exactly 0, U, R**, and every ideal is idempotent.
  - **Z(_R R) = U ≠ 0**: l(m) is an essential left ideal for each m ∈ S₀. Given a ≠ 0, a counting argument with
    "colouring" maps b_c ∈ S₀ finds b with ba ≠ 0 and bam = 0. For this S₀ must contain enough colouring maps.
  - Hence Rᵒᵖ is prime, right V (so fully right idempotent and right GV), and not right nonsingular.
  - **A** (X = ℕ × ℕ, S₀ a countable closure, under the demands above, of a seed of injections with image in some
    {x : x₁ < n}): **Aᵒᵖ is prime, right V and not right nonsingular**. It refutes Lemma 4.3 in both readings (fully right
    idempotent, and Courter's fully idempotent).
  - **B** (X a rigid countable linear order, S₀ a countable semigroup of "tame" order-embeddings X → X, closed under the
    demands above and under further transport maps; images determine elements): **B is left uniform** (Ra ∩ Rb ≠ 0 for all
    nonzero a, b). So **Bᵒᵖ is prime, right V, right uniform (finite right dimension) and not right Goldie**: a semiprime right
    Goldie ring is right nonsingular, and Z((Bᵒᵖ)_{Bᵒᵖ}) = Uᵒᵖ ≠ 0. Bᵒᵖ is prime and not simple, so it is not a finite
    product of simple rings.
- **Repair:** the left versions hold without Lemma 4.3. A fully right idempotent ring is left nonsingular: if x ∈ Z_l(R),
  write x = xz with z ∈ RxR ⊆ Z_l(R); then Rx ∩ l(z) = 0 and l(z) is essential, so x = 0. (For right V-rings this is
  G. O. Michler, O. E. Villamayor, *On rings whose simple modules are injective*, J. Algebra 25 (1973) 185–201, Cor. 2.2 and
  Lemma 2.3(b).) Left nonsingular with finite left dimension gives ACC on left annihilators, so the ring is left Goldie.
  Lean proves this for right V-rings: `DartLean.P_86_left_of_P_75_right_of_P_85_left` (`DartLean/Slop/Socle/VRingLeftNonsingular.lean`): a right V-ring with finite left uniform dimension is left Goldie. There is no repair
  for the right versions.
- **Lean (sorry-free):** `Slop/Counterexamples/Baccella1980Lemma43.lean`: `DartLean.not_baccella1980_lemma43` (prime ∧ fully
  right idempotent ⟹ right nonsingular is false) and `DartLean.not_baccella1980_lemma43_P_16` (the same for Courter's fully
  idempotent), witness Aᵒᵖ = `(R_101576 p ℚ)ᵐᵒᵖ`. `Slop/Counterexamples/Baccella1980Thm45.lean`:
  `not_baccella1980_thm45_a_imp_b`, `not_baccella1980_thm45_a_imp_c`, `not_baccella1984_thm25_1_imp_2`,
  `not_baccella1984_thm25_1_imp_3`, `not_tuganbaev2003_3_2_2`, witness Bᵒᵖ =
  `(R_101578 ℚ)ᵐᵒᵖ`. The constructions are in `Slop/Rings/R_101576/`, `Slop/Rings/R_101578/` and `Slop/SkewMonoidField/`. The
  Lean "Goldie" conclusion (finite dimension ∧ ACC on annihilators) is weaker than Baccella's (a right order in a semisimple
  ring), so the refutations are at least as strong as the stated results.

### Downstream citations

- **G. Baccella, *Generalized V-rings and von Neumann regular rings*, Rend. Sem. Mat. Univ. Padova 72 (1984) 117–133,
  Thm 2.5:** (1) R is a semiprime right GV-ring with finite right (resp. left) Goldie dimension ⟺ (2) R is a semiprime right
  GV-ring and a right (resp. left) Goldie ring ⟺ (3) R is a finite direct product of simple right V-rings that are right
  (resp. left) Goldie. The proof uses Thm 4.5. **(1) ⟹ (2) and (1) ⟹ (3), right version, are false**: Bᵒᵖ is a semiprime
  right GV-ring of finite right dimension that is not right Goldie. Lean: `not_baccella1984_thm25_1_imp_2`,
  `not_baccella1984_thm25_1_imp_3`.
- **A. A. Tuganbaev, "Max rings and V-rings", *Handbook of Algebra* 3 (2003) 565–584, 3.2(2):** restates Baccella 1984
  Thm 2.5: a semiprime right GV-ring is right (resp. left) finite-dimensional ⟺ right (resp. left) Goldie ⟺ a finite direct
  product of simple right V-rings that are right (resp. left) Goldie. **The right half is false** (Bᵒᵖ). Lean:
  `not_tuganbaev2003_3_2_2`, and `not_baccella1984_thm25_1_imp_3` for the product condition.
- Davvaz–Nazemian–Srivastava, arXiv:1605.05009v1, Thm 3.1 also uses Lemma 4.3. The published version drops it (Srivastava
  2011 entry, downstream citations).

## F.-V. Kuhlmann, *Elimination of ramification I: The generalized stability theorem*, Trans. Amer. Math. Soc. 362 (2010) 5697–5727, proof of Prop. 4.13 (p. 5721; mixed-characteristic residue-transcendental case)

- **Result:** Prop. 4.13 is the normal form used for the Kummer degree-`p` step of the generalized stability theorem
  (Thm 1.1) when `char K = 0`. Here `F` is a henselized inertially generated function field over `K`, with valuation
  `v` and residue characteristic `p`. The set `B` is the lifted Frobenius-closed basis of Lemma 4.11: its elements
  have value 0, it contains `1`, it is closed under `p`-th powers, and its residues form a Frobenius-closed basis of
  `F̄|K̄`. The proposition says that `E = F(ϑ)` with `ϑ^p = r·u`, where `u = 1 + Σ_{i∈I} c_i u_i` with `1 ≠ u_i ∈ B`,
  `0 < v c_i ≤ p/(p−1)·vp`, and `u_i ∈ B^p ⇒ v c_i > vp`. If every `v c_i ≥ vp/(p−1)`, it also allows every `u_i` to
  be a non-`p`-th power in `B`. It concludes that `[E : F] = p`.
- **Status:** **true, proof repaired.** The repair is informal. A weaker normal form, which suffices for Thm 1.1, is
  formalized in Lean, sorry-free (see **Lean**). The gap is small. The proof justifies the coefficient conditions in
  one sentence: "All further properties stated for the summands `c_i u_i` in the proposition are now obtained by a
  replacement procedure as in the proof of Proposition 4.6" (p. 5721). The termination argument of Prop. 4.6 is a
  descent on an exponent `ν`. It relies on products of monomials being monomials, and it does not transfer to a
  general basis `B`. A short descent on values, using only tools from the paper, replaces it.
- **Defect:** the proof of Prop. 4.6 takes the largest `ν` such that some summand is a `p^ν`-th power, and divides `u`
  by `(1 + Σ z_j)^{p^ν}`. It argues (p. 5714): "Since the summands ≠ c₀ in y aren't p^ν-th powers, the products
  aren't either." It then concludes by "Iterating this process until we finish with ν = 1". For a general
  Frobenius-closed basis `B`, a product of basis elements is not a basis element and must be re-expanded in `B`.
  Already at the residue level, that expansion can contain basis elements that are `p^ν`-th powers. For example, take
  the field `k(t)` with the partial-fraction basis `{t^i} ∪ {(t−a)^{−n}}`. The expansion of `1/(t−a) · 1/(t−b)^p`
  contains the term `(b−a)^{−1}(t−b)^{−p}`. So the maximal `ν` need not drop, and the descent on `ν` is not justified
  as written.
- **Repair:** a descent on values.
  - Call a summand `c·b` *bad* if `b ∈ B^p \ {1}` and `v c ≤ vp`. Let `δ` be the least value of a summand, and let
    `β` be the least value of a bad summand.
  - Let `z_j^p` run over the bad summands, and divide `u` by `(1 + Σ z_j)^p`. As in Prop. 4.6,
    `u' ≡ 1 + y·Σ_k (−Z)^k` with `Z = Σ z_j^p`, up to coefficients of value `> vp`.
  - Re-expand the products of basis elements in `B`. The expansion is approximate; it uses the density of the `K`-span
    of `B`. Its coefficients have value `≥ 0`, because `B` is valuation independent and the products have value 0. So
    every new summand has value `≥ δ + β`.
  - Thus `δ` does not decrease, and `β` grows by at least `δ` in each round. Since `F` has rank 1, the process stops
    after at most `vp/δ` rounds.
  - Then divide by `1 + c`, where `c` is the coefficient of the basis element `1` (a `p`-th power in `K`), and drop
    the summands of value `> p/(p−1)·vp` (Cor. 2.11 a)).
  - The optional clause is applied after this main normal form, so each remaining summand `c·w^p` has
    `v(c·w^p) > vp`. Replace `c·w^p` by `−p·c^{1/p}·w` (Cor. 2.11 d)). This replacement is exact, since `w ∈ B`. It
    terminates because basis elements have finite height.
  - The argument needs neither a discrete valuation nor `K` algebraically closed.
- **Lean:** sorry-free, for a weaker normal form. The full normal form of Prop. 4.13 is not formalized.
  - `DartLean.exists_good` (`DartLean/Slop/RingTheorems/T_100336/KuhlmannStability/MixedChar/Normalize.lean`) proves
    a leading-coefficient version of the normal form, with a two-phase termination argument (`phase1`, `phase2`).
  - Its hypotheses: `K` is algebraically closed; the valuation subring `O` of the field `N` (the paper's `F`)
    satisfies `IsRankOneComplete O`; `B` satisfies `MixedData K O p B`. The predicate `IsRankOneComplete O`
    (`DartLean/Slop/Valuation/RankOneComplete.lean`) says that `O` has Krull dimension `≤ 1` and is `ϖ`-adically
    complete for some nonzero `ϖ` in its maximal ideal. The formalization works with complete rank-one fields where
    the paper works with henselizations of rank 1.
  - This suffices for `DartLean.isDefectless_of_isGalois_of_charZero`
    (`DartLean/Slop/RingTheorems/T_100336/KuhlmannStability/MixedChar.lean`), and hence for Thm 1.1 and `T_100336`.
    There the hypothesis `IsRankOneComplete O` is part of `IsInertiallyGenerated K N O`.
- **Published errata / prior reports:** none known.

## S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer domains*, J. Algebra 688 (2026) 718–734, Remark 9 (p. 721)

- **Claim:** Remark 9: "The ring `O(ℂ)` of complex entire functions is not universally Japanese." The argument given is
  as follows. For a maximal ideal `𝔪` not of the form `(z − a)`, the value group of `O(ℂ)_𝔪` is a non-principal
  ultraproduct of `ℤ`. "Therefore `O(ℂ)_𝔪` is not N-2 by Lemma 18, same for `O(ℂ)` by [Stacks, Tag 032G]." Here N-2
  (Japanese) means that the integral closure in every finite extension of the fraction field is finite (Def. 1). This
  bears on `RING_000037 × PROP_000138/139`.
- **Status:** **false.** `O(ℂ)` is N-2. It is a Bézout, hence Prüfer, domain, so by Lyu's own Thm 4 (a Prüfer domain is
  N-2 iff it is universally Japanese) it is universally Japanese.
- **Defect.** The remark misapplies Lemma 18: a valuation ring with value group `Γ` is N-2 ⟺ it is defectless and either
  `Γ` is divisible, or `Γ` has a least positive element `ε` with `Γ/ℤε` divisible. Take `Γ = *ℤ = ℤ^ℕ/𝒰`, Lyu's value
  group. It has least positive element `1`. Also `*ℤ/ℤ` is divisible: for `n ≥ 1` and `γ ∈ *ℤ`, write
  `γ = n⌊γ/n⌋ + (γ mod n)` coordinatewise. The remainder takes only the values `0,…,n−1`, so it is `𝒰`-almost constant,
  that is, a standard integer. Finally, the residue field of `O(ℂ)_𝔪` contains `ℂ`, so it has characteristic 0, and a
  valuation ring with residue characteristic 0 is defectless. So Lemma 18, applied to Lyu's own value-group description,
  says that `O(ℂ)_𝔪` **is** N-2. The conclusion `O(ℂ)` N-2 is proved below without that description.
- **Repair:** delete Remark 9. The main theorems of the paper do not depend on it.
- **Lean (sorry-free):** `DartLean.P_138_R_37` in `DartLean/Slop/Rings/R_37/Properties.lean` states that the ring of
  entire functions is N-2. Its proof uses only the point localizations `O(ℂ)_{(z−s)}`, which are PIDs (DVRs), and none
  of the non-point maximal ideals. Let `A` be a domain with fraction field `K`, and let `O_s` (`s ∈ S`) be PID overrings
  with `⋂ O_s = A`. Assume that `A` interpolates modulo every `d ≠ 0`: for any `x_s ∈ O_s` there is `a ∈ A` with
  `a − x_s ∈ d·O_s` for all `s`. The abstract theorem `DartLean.finite_integralClosure_of_local`
  (`DartLean/Slop/CommutativeAlgebra/FiniteIntegralClosureOfLocal.lean`) shows that then the integral closure of `A` in every finite
  separable `L/K` is a finite `A`-module. Its proof bounds the closure by a trace-dual lattice, takes local bases over
  each PID `O_s`, and glues them by interpolation. For `O(ℂ)` the interpolation hypothesis is the Mittag-Leffler
  theorem, and the intersection hypothesis is divisibility by orders of zeros (`DartLean/Slop/Rings/R_37/EntireLocal.lean`).
  Characteristic 0 makes every finite extension separable. Universal Japaneseness then follows from the formalized rule
  `T_100336` (Lyu, Thm 4) together with Bézout ⟹ Prüfer.
- **Published errata:** none found.

## A. N. Alahmadi, S. K. Jain, A. Leroy, A. Sathaye, *Decompositions into products of idempotents*, Electron. J. Linear Algebra 29 (2015), 74–88, Lemma 3.7

- **Result:** Lemma 3.7 (p. 82): "A simple right (or left) self-injective ring is unit regular and hence right
  (or left) QE and Dedekind finite." In DaRT terms: simple (`PROP_000003`) ∧ right self-injective
  (`PROP_000080`) ⟹ unit regular (`PROP_000013`) ∧ Dedekind finite (`PROP_000041`), and the mirror statement.
- **Status:** **false**, informal. The counterexample is a published textbook example (Goodearl, Example 10.11,
  cited below). The analysis of the defect is informal. What survives: a simple right self-injective ring is von
  Neumann regular.
- **Definitions:** as in the paper (§1). An element `a` of a ring `R` is *unit regular* if `aua = a` for some unit
  `u`, and `R` is unit regular if every element is. `R` is *Dedekind finite* (directly finite) if `ab = 1` implies
  `ba = 1`. QE abbreviates quasi-Euclidean. In the proof of the lemma, "singular element" is used as a synonym of
  "non-unit". For `a ∈ R`, `r(a)` and `l(a)` denote the right and left annihilators of `a`.
- **Defect:** the proof reads: "Such a ring, by Utumi's theorem, is regular (cf [21]). By invoking a result due to
  O'Meara (cf. Theorem 2.8, [8]), every singular element, equivalently, non-unit is a product of idempotents. Thus
  each non-unit is unit regular." Here [8] is J. Hannah, K. C. O'Meara, *Products of idempotents in regular rings,
  II*, J. Algebra 123 (1989) 223–239. The cited theorem is correct but misapplied.
  - Hannah–O'Meara Theorem 2.8 (p. 235): for `R` right self-injective and regular, an element `a` is a product of
    idempotents if and only if `Rr(a) = l(a)R = R(1 − a)R`.
  - In a simple ring, `R(1 − a)R = R` for `a ≠ 1`. So a non-unit `a` is a product of idempotents if and only if
    `r(a) ≠ 0` and `l(a) ≠ 0`.
  - This holds for every non-unit only when `R` is directly finite. Suppose `yx = 1 ≠ xy`. Then `x` is a non-unit
    with `r(x) = 0 ≠ l(x)`, so `x` is not a product of idempotents.
  - The same conclusion follows directly. If a product of idempotents `e₁⋯eₙ` has zero right annihilator, then
    `eₙ = 1`, then `eₙ₋₁ = 1`, and so on, so the product equals `1`.
  - So the argument silently assumes direct finiteness, which is part of what the lemma claims.
- **Counterexample:** K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, Example 10.11 (pp. 114–115).
  - Let `V` be an infinite-dimensional vector space over a field `F`. Put `Q = End_F(V)` and
    `M = {x ∈ Q : dim xV < dim V}`. Let `R` be the maximal right quotient ring of `Q/M`.
  - `Q/M` is a simple regular ring, and `R` is simple, regular and right self-injective (of Type III).
  - `R` is not Dedekind finite. Since `V ≅ V ⊕ V`, there are `x, y ∈ Q` with `yx = 1` and `xy` a projection whose
    kernel has dimension `dim V`. Then `1 − xy ∉ M`, so `yx = 1 ≠ xy` already in `Q/M ⊆ R`.
  - Hence `R` is not unit regular either.
  - The opposite ring `Rᵒᵖ` refutes the left version.
- **Repair:** the true part is Utumi's theorem: a simple right self-injective ring is von Neumann regular
  (`J(R) = Z(R_R)`, and `R/J(R)` is regular). Unit regularity and Dedekind finiteness hold when the ring is
  self-injective on **both** sides: by Goodearl, *Von Neumann Regular Rings*, Theorem 9.29, a regular, right
  self-injective, left ℵ₀-injective ring is directly finite, and hence it is unit regular by Theorem 9.17.
- **Lean:** none.
- **Published errata / prior reports:** none known.

## S. Page, *Regular FPF rings*, Pacific J. Math. 79 (1978) 169–176, Proposition 3

- **Result:** Prop. 3 (p. 171): "Let R be a ring with Z(R) = 0. If R is left FPF then every left ideal is an essential
  submodule of a direct summand of R." In DaRT's terms the claim is: left nonsingular ∧ left FPF ⟹ left CS.
- **Status:** **false**, formalized in Lean, sorry-free, for the mirror image of Prop. 3 (right nonsingular ∧ right
  FPF ⟹ right CS): the ring `Λ` below is right nonsingular and right FPF but not right CS. What survives:
  - Prop. 4 (regular left FPF ⟹ left self-injective) is proved from Prop. 3, and it is still true. For regular rings
    the step "essential in a direct summand" holds by Faith–Page 1984, 3.13A–C, whose proof goes through the flat
    epimorphism `R → Q` (3.12) instead.
  - Thm 9 (a regular ring is left FPF if and only if it is left self-injective of bounded index) is unaffected.
- **Definitions:** `Z(R)` is the left singular ideal. A ring is left FPF if every finitely generated faithful left
  module generates `R`-Mod (p. 169). A ring is left CS if every left ideal is essential in a direct summand of `_R R`.
  For a left ideal `L`, `L^⊥ = {x : Lx = 0}` is its right annihilator. "Faith–Page 1984" is C. Faith and S. Page, *FPF Ring Theory*,
  LMS Lecture Note Series 88, CUP 1984.
- **Defect:** let `L` be a left ideal and `B` a complement of `L`. The proof tests the FPF property on
  `M = R/L ⊕ R/B` and concludes `L^⊥ + B^⊥ = R`. The test gives only `1 ∈ R·L^⊥ + R·B^⊥`, which is the trace ideal.
  The stronger claim `L^⊥ + B^⊥ = R` already fails in the ring `M₂(ℤ)`, which is nonsingular and FPF, although the
  conclusion of Prop. 3 holds there:
  - let `e = [[1, 1/2], [0, 0]] ∈ M₂(ℚ)`, `L = M₂(ℚ)e ∩ M₂(ℤ)` and `B = M₂(ℚ)(1 − e) ∩ M₂(ℤ)`, a complement of `L`;
  - then `L^⊥ = (1 − e)M₂(ℚ) ∩ M₂(ℤ)` and `B^⊥ = eM₂(ℚ) ∩ M₂(ℤ)`;
  - if `1 = x + y` with `x ∈ L^⊥` and `y ∈ B^⊥`, then `y = e`, and `e ∉ M₂(ℤ)`.
- **Counterexample** (mirror image). Let `T = K[t; α, δ]` be Cohn's simple left PID (`RING_000118`; P. M. Cohn,
  *Skew Fields*, CUP 1995, Ch. 2, Ex. 8), with `ta = α(a)t + δ(a)` and `α` not onto, and let `D` be its left quotient
  division ring. Let `R = {x ∈ ∏_ℕ D : xₙ ∈ T for all but finitely many n}` and `Λ = M₂(R)`.
  - *`R` is reduced, hence right nonsingular, and right FPF.* The FPF argument is that of D. Herbera and P. Menal, *On
    rings whose finitely generated faithful modules are generators*, J. Algebra 122 (1989) 425–438, Prop. 1.5(ii),
    using that `T` is uniformly simple. Both properties pass to `Λ`.
  - *`Λ` is not right CS.* Take `c ∉ α(K)`, and let `a = (t)` and `b = (ct)` be constant sequences. Then
    `aT ∩ bT = 0`. Let `L` be the right annihilator of `C = [[a, b], [0, 0]]` in `Λ`. The matrix with first column
    `(−a⁻¹b, 1)` at a single coordinate `N`, and zero elsewhere, is a nonzero element `w` of `L`. `L` is a right
    annihilator in a right nonsingular ring, hence closed, so if `Λ` were right CS then `L = eΛ` for an idempotent
    `e`. Choose `N` such that the entries of `e` lie in `T` at `N`. Each column `(p, q)` of `e(N)` satisfies
    `ap + bq = 0` with `p, q ∈ T`, so `e(N) = 0`. Then `w = ew` vanishes at `N`, a contradiction.
  - `R` itself is CS, so passing to the matrix ring is needed.
- **Repair:** add the hypothesis "left semihereditary"; left nonsingularity then follows. The corrected statement is:
  left semihereditary ∧ left FPF ⟹ left CS. The proof uses Faith–Page 1984, 3.12, and the argument of 3.13A–C.
- **Lean:** the repair is `T_100522` (`DartLean/Slop/RingTheorems/T_100522.lean`), sorry-free: left semihereditary ∧
  left FPF ⟹ left CS. Its docstring records the failed attempt at the original statement. The counterexample `Λ` is
  `R_101665` (`DartLean/Slop/Rings/R_101665/`): `P_73_right_R_101665`, `P_79_right_R_101665` and
  `not_P_110_right_R_101665`, all sorry-free, the last from `R_100919.not_P_110_right_matrix`
  (`DartLean/Slop/Rings/R_100919/AlmostAllProduct/MatrixNotCS.lean`).
- **Published errata / prior reports:** none known. Herbera–Menal's Example 1.6 answers Faith–Page's Open Question 11
  ("Is a nonsingular FPF ring R necessarily semihereditary?") negatively. It does not mention Prop. 3.

## P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Lemma 2.4.7 (p. 131)

- **Result:** "Let R be a filtered ring such that R₍₀₎ is a field. Then R satisfies (left and
  right) pan-ACC." A filtration (p. 125) is `v : R → ℕ ∪ {−∞}` with:
  - V.1: `v(x) ≥ 0` for `x ≠ 0`, and `v(0) = −∞`;
  - V.2: `v(x − y) ≤ max{v(x), v(y)}`;
  - V.3: `v(xy) ≤ v(x) + v(y)`;
  - V.4: `v(1) = 0`.

  `R₍ₕ₎ = {x : v(x) ≤ h}`. Pan-ACC means ACCₙ (ACC on `n`-generated one-sided ideals) for every `n`
  (pp. xvii, 112). The lemma assumes no weak algorithm.
- **Status:** **false.**
- **Counterexample:** let `E = k[x] + y·k[x, x⁻¹, y] ⊂ k[x, x⁻¹, y]`, a commutative domain with
  `k`-basis the monomials `xᵃyᵇ` with `b ≥ 1` (any `a ∈ ℤ`) or `b = 0`, `a ≥ 0`. Set
  `v(xᵃyᵇ) = max(a, 0) + b`, and let `v(f)` be the maximum over the support of `f`.
  - V.1, V.2 and V.4 are clear. V.3 holds because `supp(fg) ⊆ supp f + supp g` and
    `max(a + a′, 0) ≤ max(a, 0) + max(a′, 0)`.
  - `v(xᵃyᵇ) = 0` forces `b = 0` and `a ≤ 0`, and in `E` this forces `a = 0`. So `E₍₀₎ = k`.
  - `yx⁻ⁿ = yx⁻⁽ⁿ⁺¹⁾·x`, so `yE ⊆ yx⁻¹E ⊆ yx⁻²E ⊆ ⋯`. Each inclusion is strict, because the only
    candidate quotient `x⁻¹` is not in `E`. So ACC₁ fails, on both sides.
- **Defect.** The proof says that a right ideal generated by at most `n` elements "has a weak
  `v`-basis `a₁, …, aₘ` (`m ≤ n`)". This is false. For the principal ideal `a = yx⁻ⁿE` we have
  `a₍₀₎ = 0` and `a₍₁₎ = span_k{y, yx⁻¹, …, yx⁻ⁿ}`. So the number of `v`-generators in degree 1 is
  `r₁(a) = n + 1` (p. 130), and every weak `v`-basis has at least `n + 1` elements. A second
  counterexample is the semifir of Cohn's own Exercise 3.2.3, which fails right ACCₙ, filtered by
  giving every generator degree 1.
- **Repair:**
  - If `R₍₀₎` is a field and `R` has the `n`-term weak algorithm, then `R` has left and right
    ACCₘ for `m ≤ n`. By Lemma 2.4.3, an `m`-generated right ideal has a generating `m`-tuple that
    is not strongly `v`-dependent. By the `m`-term weak algorithm this tuple is `v`-independent,
    hence a weak `v`-basis with at most `m` elements, and Cohn's indicator argument then works. The
    left side follows by Prop. 2.4.1.
  - If `v` is a degree function and `R₍₀₎` is a field, then ACC₁ holds.
  - So Proposition 2.4.8 ("n-term weak algorithm ⟹ n-fir with left and right pan-ACC") is proved
    only for ACCₘ with `m ≤ n`. Its `n`-fir part is unaffected. The hint to Exercise 2.4.2 also
    cites Lemma 2.4.7, but uses it only in the ACC₁ form, which survives.
- **Verification:** informal. The counterexample and the repair have been checked by an
  independent LLM referee, not by a human.
- **Lean:** none.

## S. S. Page, *Semiperfect FPF rings*, Proc. Amer. Math. Soc. 89 (1983) 395–401, Corollary 2.4 (= C. Faith, S. Page, *FPF Ring Theory*, LMS Lecture Note Series 88 (1984), Cor. 2.14)

- **Result:** "If R is right FPF semiperfect and Q = Q^r_max(R), then J(R) ⊇ J(Q) = Z_r(R) = Z_r(Q)."
- **Status:** **false** as stated. The counterexample is the ring `T` below (Dubrovin's chain ring). It is local, right FPF and
  right Kasch, so `Q^r_max(T) = T`, and the corollary would give `J(T) = Z_r(T)`. But `x̄ = ē₋₁ ∈ J(T)` has `r(x̄) = 0`, so
  `x̄ ∉ Z_r(T)`.
- **Defect.** The whole proof is "for a right self-injective ring we have Z_r(Q) = J(Q) by Utumi". So it assumes that
  `Q^r_max(R)` is right self-injective, which the paper does not prove. In `T` it fails: `Q = T`, and `T` is not right
  self-injective. Combined with M. F. Yousif, *On semiperfect FPF-rings*, Canad. Math. Bull. 37 (1994), Thm 1 (a semiperfect
  right FPF ring is right self-injective iff `J = Z_r`), the corollary would make every semiperfect right FPF right Kasch ring
  right PF, i.e. answer Faith–Page Open Question 7 ("Is every right FPF Kasch ring right PF?") yes in the semiperfect case. `T`
  shows that this is false.
- **Repair:** add the hypothesis that `Q^r_max(R)` is right self-injective. Then Utumi's lemma gives `J(Q) = Z_r(Q)`.
- **Counterexample `T`** (N. I. Dubrovin, *On chain rings*, Uspekhi Mat. Nauk 37:4 (1982) 139–140, closing example; also
  cited in R. Mazurek, *Remarks on zero-divisors in chain rings*, Arch. Math. 52 (1989) 428–432, after Cor. 9). Below is an
  explicit version.
  - *Group.* `N = ⊕_{i∈ℤ} ℤe_i`, ordered lexicographically with the smallest index dominant. The shift `t·e_i = e_{i−1}`
    preserves this order. `G = N ⋊ ⟨t⟩`, where the `t`-exponent is dominant and ties are broken in `N`. This is a bi-order.
    `H = {x ∈ N : x_i = 0 for i < 0}` is a convex subgroup with `t⁻¹Ht = {x_i = 0 for i < 1} ⊊ H`.
  - *Ring.* `D = K((G))` is the Malcev–Neumann division ring of well-ordered series over a field `K`, with `v = min supp`.
    `S = {0} ∪ {d : v(d) ≥ h for some h ∈ H}` is a two-sided chain domain (a total valuation ring of `D`) with maximal ideal
    `J = {d : v(d) > H}`. For the monomial `a = t`, `t⁻¹Ht ⊆ H` gives `Sa ⊆ aS`, so `aJ` is an ideal of `S`. Put
    `T = S/aJ`.
  - *Local, uniserial, right Kasch.* `T` is a local two-sided chain ring. `ā ≠ 0` and `āJ(T) = 0`, so `āT` is simple. Since
    `T_T` is uniserial, `āT` is the unique minimal right ideal. It is two-sided because `Tā ⊆ āT`. Hence `T` is right Kasch,
    and `Q^r_max(T) = T`, since a right Kasch ring has no proper dense right ideals.
  - *The element `x̄`.* `x = e₋₁ ∈ J`. Also `xa = t·(t⁻¹e₋₁t) = t·e₀`, and `e₀ ∈ H`, so `xa ∉ aJ` and `x̄ā ≠ 0`. Every nonzero
    right ideal contains `ā`, so `r(x̄) = 0`. Hence `x̄ ∉ Z_r(T)`, and `T` is not right self-injective (in a local right
    self-injective ring, `r(x) = 0` forces `x` to be a unit). On the other hand `āx̄ = 0`, since `ax ∈ aJ`.
  - *Right FPF.* Let `V′ = aSa⁻¹ ⊇ S`. This is exactly `{d ∈ D : d·aJ ⊆ aJ}`, because `{d : dJ ⊆ J} = S`. Put `W = V′/aJ`.
    - `W` is a uniserial essential extension of `T_T`. It is injective by Baer's criterion.
      - For a principal right ideal `x̄T`, we have `r(x̄) = x⁻¹aJ/aJ`, and a map `x̄ ↦ ȳ` is left multiplication by `yx⁻¹ ∈ V′`.
      - A non-finitely generated right ideal is an increasing union of principal ones. The solution sets are cosets of
        `{d : supp d ⊆ Σ_α}` for decreasing upper sets `Σ_α ⊆ G`, and the coefficientwise limit has well-ordered support.
        This is spherical completeness of Malcev–Neumann series.
    - So `E(T_T) = W`.
    - A finitely generated `U` with `T ⊆ U ⊆ W` is `ȳT` with `y⁻¹ ∈ S` and `a⁻¹ya` a unit of `S`, so `U ≅ T`.
    - For a finitely generated faithful module `X`, some `x ∈ X` has `r(x) = 0`, because the two-sided ideal `āT` lies in
      every nonzero right ideal. Extend `T ≅ xT` to `X → W`. The image is finitely generated and contains `T`, so it is
      `≅ T`, and `X` maps onto `T_T`.
    - An independent check: `T` satisfies V. P. Camillo's characterization of basic semiperfect right FPF rings (*How injective is a
      semiperfect F.P.F. ring?*, Comm. Algebra 17 (1989), doi:10.1080/00927878908823828).
- **Verification:** formalized in Lean, sorry-free: `not_page1983_cor24` and `not_page1983_cor24_kasch`
  (`DartLean/Slop/Counterexamples/Page1983Cor24.lean`), with witness `T` over `ℚ` (`R_100365`, `DartLean/Slop/Rings/R_100365/`):
  local, right FPF, right Kasch, `Q^r_max(T) = T`, and `x̄ ∈ J(T)` with `r(x̄) = 0`, so `x̄ ∉ Z_r(T)`. **Deviation:** the
  Lean ring is not built from Malcev–Neumann series. Splitting each series by its `t`-exponent gives
  `K((G)) = F((t; σ))` with `F = K((N))` a commutative Hahn field, and then `T = S/tJ(S)` is the trivial extension
  `S₀ ⋉ F/J₀` with left action twisted by `τ(s) = t⁻¹st`. Lean defines `T` as that twisted trivial extension. The
  identification with Dubrovin's description is argued in the module docstring, not proved in Lean.
- **Note.** Faith–Page Cor. 2.2D ("a local right FPF ring is right selfinjective iff rad R consists of zero divisors"; also
  C. Faith, *Rings and Things and a Fine Array of Twentieth Century Associative Algebra*, Cor. 5.44A(2)) is correct only if
  "zero divisor" means "has nonzero right annihilator", which is what its proof uses. Under the two-sided reading `T` is a
  counterexample: every element of `J(T)` is killed on the left by `ā`.

## T. G. Faticoni, *Semi-perfect FPF rings and applications*, J. Algebra 107 (1987) 297–315, Lemma 3.2(d), Thm 3.3(a)/(c), Lemma 5.2, Thm 5.1 (b), (c) ⟹ (a) and (c′) ⟹ (a)

- **Result:** five statements and the paper's own correction.
  - Lemma 3.2(d) (p. 307), for a semi-perfect, self-basic right FPF ring `S`: "𝒞_r(0) = 𝒞(0) = 𝒞(Z_r(S)) is a left and
    right Ore set in S."
  - Thm 3.3 (pp. 307–308), for a semi-perfect right FPF ring `R`: "(a) R possesses a semi-perfect, right
    self-injective, classical (left and right) ring of quotients, Q, formed by localizing at the classically
    localizable ideal Z_r(R)" and "(c) 𝒞_l(0) = 𝒞_r(0) = 𝒞(Z_r(R))". The abstract restates (c): "the set of left
    regular elements of R is the set of right regular elements of R is the set of elements regular modulo Z_r(R)".
  - Lemma 5.2 (p. 311): "Let R be a semi-perfect, right FPF ring. If Soc(R_R) is right essential in R, then R is right PF."
  - Thm 5.1 (p. 311), for a semi-perfect ring `R`, says that the following are equivalent: (a) `R` is right PF; (b) `R` is right
    FPF and `Soc(R_R)` is right essential; (c) `R` is right FPF and right Kasch; (c′) `R` is right FPF and left Kasch.
    (Condition (b′) is not discussed here.)
  - Note added in proof (p. 314): "Lemma 3.2d and Theorem 3.3c are flawed. Assume 𝒞_r(0) = 𝒞(0) in 3.2d, 3.3, 3.4,
    4.2, and 5.1–5.5."
- **Status:** formalized in Lean, sorry-free, except where marked informal below.
  - *As printed, without the note's hypothesis `𝒞_r(0) = 𝒞(0)`:* Lemma 3.2(d), Thm 3.3(c), the "right self-injective"
    and "formed by localizing at Z_r(R)" parts of Thm 3.3(a), Lemma 5.2, and Thm 5.1 (b) ⟹ (a) and (c) ⟹ (a) are
    **false**. One ring `T` refutes all of them. So the note's hypothesis is needed for each of these items. The note
    names only 3.2d and 3.3c as flawed, which understates the damage.
  - *Thm 3.3(a), "classical (left and right)":* **true, proof repaired.** The printed proof uses 3.2(d). The statement
    holds without the note's hypothesis: every semi-perfect right FPF ring is right Ore and left Ore.
  - *Thm 5.1 (c′) ⟹ (a):* **false, even with the note's hypothesis.** What survives is "(c′) ⟹ `R` is right
    self-injective".
- **Definitions:** `r(c)` and `l(c)` are the right and left annihilators of `c`. Following Faticoni (1.2):
  - `𝒞_r(0) = {c : r(c) = 0}` is the set of right regular elements, and `𝒞_l(0) = {c : l(c) = 0}` is the set of left
    regular elements;
  - `𝒞(0) = 𝒞_r(0) ∩ 𝒞_l(0)` is the set of regular elements, and `𝒞(I)` is the set of elements that are regular
    modulo the ideal `I`;
  - `Z_r(R)` is the right singular ideal.

  The hypothesis `𝒞_r(0) = 𝒞(0)` says that every right regular element is left regular. A ring is right Kasch if
  every simple right module embeds in it. `Q^r_max(R)` is the maximal right quotient ring and `Q^ℓ_cℓ(R)` is the
  classical left quotient ring.
- **Defect:**
  - *Lemma 3.2(d) and Thm 3.3(c).* The note added in proof concedes both. The two results state different formulas:
    3.2(d) asserts `𝒞_r(0) = 𝒞(0)` for self-basic `S`, and 3.3(c) asserts `𝒞_l(0) = 𝒞_r(0)` for `R`. Each fails as soon
    as some right regular element is not left regular.
  - *Thm 3.3(a), two-sided part.* The proof that the classical right quotient ring is also the classical left quotient
    ring cites 3.2(d). So, as printed, it is unproved without the note's hypothesis.
  - *Thm 5.1 (c′) ⟹ (a).* The proof (p. 312) is "(c′) ⟹ (a) follows as in (c) ⟹ (a)". That argument shows only that
    `R` is its own classical quotient ring: a regular `c` has `Rc = R`, since otherwise `r(Rc) = r(c) ≠ 0` by left
    Kasch. Then 3.3(a) makes `R` right self-injective. In (c) ⟹ (a) right Kasch is a hypothesis. In (c′) it is not.
    So the step from right self-injective to right PF (equivalently, to right Kasch) is missing.
- **Counterexample:** two rings.
  - *Without the note's hypothesis: Dubrovin's chain ring `T`* (constructed in the Page 1983 entry above). `T` is
    local, hence semi-perfect and self-basic. It is right FPF and right Kasch, and its right socle `āT` is essential.
    It is not right self-injective, hence not right PF. Its element `x̄ = ē₋₁` is right regular and not left regular:
    `āx̄ = 0`. So `T` violates `𝒞_r(0) = 𝒞(0)`.
    - `T` refutes Lemma 3.2(d): `x̄ ∈ 𝒞_r(0)` and `x̄ ∉ 𝒞(0)`.
    - `T` refutes Thm 3.3(c) and the abstract's sentence: `x̄ ∈ 𝒞_r(0)` and `x̄ ∉ 𝒞_l(0)`.
    - `T` refutes Lemma 5.2 and Thm 5.1 (b) ⟹ (a): it is semi-perfect and right FPF with essential right socle, and
      not right PF.
    - `T` refutes Thm 5.1 (c) ⟹ (a): it is semi-perfect, right FPF and right Kasch, and not right PF.
    - `T` refutes the "semi-perfect, right self-injective" part of Thm 3.3(a). The regular elements of `T` are units:
      a nonunit `c` gives a proper right ideal `cT`, and the left annihilator of `cT` is nonzero because `T` is right
      Kasch. So `T` is its own classical ring of quotients, and `T` is not right self-injective.
    - `T` refutes "formed by localizing at Z_r(R)" in Thm 3.3(a) (informal): `x̄ ∈ 𝒞(Z_r(T))`, and `x̄` is not invertible in any
      overring.
  - *With the note's hypothesis: `R = A∞ᵒᵖ`*, against Thm 5.1 (c′) ⟹ (a). Let `K` be a field.
    - *Construction.* Put `B₀ = K` and `B_{n+1} = B_n ⋉ Hom_K(B_n, K)`. This is the trivial extension of `B_n` by the
      injective cogenerator of the finite-dimensional right `B_n`-modules, with left action through the augmentation
      `B_n → K`. Let `A∞ = lim← B_n`, the ring of compatible sequences. It is a local algebra `A∞ = K ⊕ J`. Let
      `R = A∞ᵒᵖ`. This is a one-slot simplification of the profinite algebra dual to a coalgebra of M. C. Iovanov, *The
      generating condition for coalgebras*, arXiv:1110.1537 (2011), §4, which glues one piece per indecomposable
      finite-dimensional comodule.
    - *(i) Slots.* Each `Hom_K(B_n, K)` sits in `A∞` as a right ideal, and every finite-dimensional right `B_n`-module
      embeds in a power of it.
    - *(ii) `A∞` is left self-injective.* Use Baer's criterion. For a left ideal `L` and `φ : L → A∞`, the solution
      sets `{c : ac = φ(a)}`, restricted to level `n`, are decreasing cosets with finite-dimensional layers. Testing
      with slot elements shows that each is nonempty. A decreasing sequence of such cosets in the complete module `A∞`
      has a common point.
    - *(iii) Annihilators of `J`.* `r_{A∞}(J) = 0`, since an element of `r_{A∞}(J)` kills every slot. And
      `l_{A∞}(J) ≠ 0`: it contains the level-0 slot element.
    - *(iv) `R` is local and right self-injective*, by (ii), and `r_R(J) ≠ 0 = l_R(J)`, by (iii).
    - *(v) `R` is right FPF.* For `0 ≠ x ∈ r_R(J)` we have `Rx = Kx ⊆ xR`, so `xR` is an ideal. To conclude that `R`
      is strongly right bounded, one also needs every nonzero right ideal of `R` to contain such an `x`. That
      step is not written out here; the Lean proof supplies it (`R_101639.P_79_left_Ainf`). Then `R` is right FPF by Faith–Page
      1984, Cor. 1.4: a right self-injective, strongly right bounded ring is right FPF.
    - *(vi) `R` is left Kasch:* `Kx ≅ R/J` is a minimal left ideal.
    - *(vii) `R` is not right Kasch,* so not right PF: `l_R(J) = 0` means that `R` has no minimal right ideal.
    - *(viii) `R` satisfies `𝒞_r(0) = 𝒞(0)`,* and both sets are the group of units. In a local right self-injective
      ring, `r(c) = 0` makes `cR ≅ R_R` a direct summand, so `c` is a unit.
    - Iovanov's original ring, with `K` algebraically closed, has the same properties by the same argument. This is
      informal.
- **Repair:**
  - *Lemma 3.2(d), Thm 3.3(c), Lemma 5.2, Thm 5.1 (b) ⟹ (a) and (c) ⟹ (a):* assume `𝒞_r(0) = 𝒞(0)`, as the note added
    in proof says.
  - *Thm 3.3(a), two-sided part:* every semi-perfect right FPF ring is right Ore and left Ore.
    - Right Ore is our own proof. Right multiplication by a regular `s` extends to an automorphism of `E(R)`. Page's
      Thm 2.1 writes `Rs + Rb = Rd`, and stable range one supplies the Ore multiplier. No published proof without the
      regularity hypothesis is known to us.
    - Left Ore, with `Q^ℓ_cℓ(R) = Q^r_max(R)`, is T. G. Faticoni, *Localization in finite-dimensional FPF rings*,
      Pacific J. Math. 134 (1988) 79–99, Prop. 4.9.
  - *Thm 5.1 (c′):* keep "(c′) ⟹ `R` is right self-injective". This holds unconditionally, even without
    semi-perfectness: right FPF ∧ left Kasch ⟹ semilocal, and semilocal ∧ right FPF ∧ left Kasch ⟹ right
    self-injective. The equivalence of (c′) with right PF has to be dropped.
  - *Consequences.* Faith–Page 1984, Open Question 7, has a negative answer under both one-sided readings of "Kasch":
    `T` for right Kasch and `A∞ᵒᵖ` for left Kasch. The claim on p. 312 that 5.1(c), (c′) and (4.1) "combine to prove"
    that a semi-perfect ring is PF iff it is right PF and left upper-FPF loses its (c′) ingredient.
- **Lean:** all sorry-free.
  - `DartLean/Slop/Counterexamples/Faticoni1987.lean`, with witness `T = R_100365 ℚ` (same deviation as in the Page
    1983 entry):
    - `not_faticoni1987_lemma32d` and `not_faticoni1987_thm33c`: a right regular element need not be left regular;
    - `not_faticoni1987_lemma52`: Lemma 5.2 and Thm 5.1 (b) ⟹ (a);
    - `not_faticoni1987_thm51_c_imp_a`: Thm 5.1 (c) ⟹ (a);
    - `not_faticoni1987_thm33a`: a weaker form of 3.3(a), "there is a right self-injective classical right quotient
      ring".
  - `DartLean/Slop/Counterexamples/Faticoni1987Thm51.lean`, with witness `R` over `ℚ` (`R_101639`,
    `DartLean/Slop/Rings/R_101639/`): `not_faticoni1987_thm51_c'_imp_a`. The same file also refutes the version
    without the note's hypothesis and the left-Kasch reading of Faith–Page Open Question 7.
  - `T_100528`: semi-perfect ∧ FPF on the left or right ⟹ left Ore (its mirror gives right Ore from right FPF); the Ore part of Faticoni 1988, Prop. 4.9.
  - Applying `FPFKaschSemilocal.semilocal` to the opposite ring gives semilocality from right FPF
    and left Kasch. `FPFKasch.injective_of_P_81_right` then gives right self-injectivity on the
    same opposite-ring reading.
- **Published errata / prior reports:** the paper's own note added in proof (p. 314), quoted above. It names only
  Lemma 3.2d and Thm 3.3c as flawed and does not address Thm 5.1 (c′) ⟹ (a). H. Yoshimura, *Finitely pseudo-Frobenius
  rings*, in *International Symposium on Ring Theory*, Trends in Mathematics, Birkhäuser 2001, 401–420, Thm 1.1(2),
  states Faticoni's Cor. 4.2 under the condition "that every right regular element of R is left regular". No other
  report is known.

## C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88, CUP 1984, Open Question 6 (p. 0.1) and footnote on p. 1.8

- **Claim:** two assertions of fact.
  - Open Question 6 (p. 0.1): "If R is right FPF is Q_cℓ = Q^r_max(R)? Answer is yes if R is right nonsingular
    (semiprime) by Chapter 3, or if R is commutative by a theorem of Faith [82a]." The question itself is not under
    audit. The assertion under audit is "Answer is yes if R is right nonsingular (semiprime) by Chapter 3".
  - Footnote on p. 1.8: "any right nonsingular FPF ring R has a right quotient ring Q_cℓ(R) that is Morita equivalent
    to a strongly regular ring."
- **Status:** both assertions are **false**, the footnote under the reading "right FPF" fixed in Definitions. A
  reduced right FPF ring need not be right Ore, so `Q_cℓ(R)` need not exist. Formalized in Lean, sorry-free; the
  identification `Q^r_max(R) = ∏D` for the counterexample is informal. What survives:
  - Chapter 3 proves that for a nonsingular right FPF ring `R`, the ring `Q^r_max(R)` is also the maximal left
    quotient ring (Thm 3.16A, Page) and `R → Q^r_max(R)` is a flat epimorphism (3.12). It says nothing about classical
    quotient rings.
  - With the classical left quotient ring `Q^ℓ_cℓ(R)` in place of `Q_cℓ`, the answer in Open Question 6 is true for
    semiprime `R`. W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984) 1729–1750, Thm 1.3, proves
    that `Q^ℓ_cℓ(R)` exists and equals `Q^r_max(R)`.
  - If "FPF" in the footnote is read as FPF on both sides, the footnote is not refuted: the counterexample is not left
    FPF. Burgess's theorem and its mirror image make a semiprime ring that is FPF on both sides left Ore and right
    Ore, so `Q_cℓ(R)` exists. The Morita-equivalence clause is not examined under this reading.
- **Definitions:**
  - *`Q_cℓ`.* The book defines `Q_cℓ(R)`, with no superscript, as the classical right quotient ring (p. 1.17): "A
    ring R has a classical or full right quotient ring, denoted Q_cℓ(R), or just Q_cℓ ... A necessary and sufficient
    condition for the existance of Q_cℓ is the right Ore condition". On p. 5.4 the book also reads Faith's conjecture
    as "the right maximal quotient ring is the classical right quotient ring". `Q^r_max(R)` is the maximal right
    quotient ring, and `Q^ℓ_cℓ(R)` is the classical left quotient ring.
  - *"FPF" in the footnote.* The book defines only the one-sided notion: "A ring is said to be right FPF (FP2F) if
    every finitely generated (presented) faithful right module is a generator" (Def. 1.1B). It states no convention
    for the unqualified word "FPF". Where it means both sides it says so: "2-sided FPF rings" in Open Question 6
    itself, and "FPF (both sides) if R is FPF (one side)" in the introduction to Chapter 3 (p. 3.1). This entry
    therefore reads "right nonsingular FPF" in the footnote as "right nonsingular right FPF". This matches the
    footnote's context, Cor. 1.4, which concerns right FPF rings, and it matches the hypothesis of Open Question 6.
  - *"(semiprime)".* The book's introduction says that "right nonsingular right FPF rings are semiprime (and
    conversely)". The counterexample is both right nonsingular and semiprime, so it refutes the assertion under
    either word.
- **Counterexample:** let `T = K[t; α, δ]` be Cohn's simple left principal ideal domain (P. M. Cohn, *Skew Fields*,
  CUP 1995, Ch. 2, Ex. 8; DaRT `RING_000118`). Here `K` is the free field on `x_ij` (`i, j ∈ ℕ`) over a field of
  characteristic 0, `α(x_ij) = x_{i+1,j}`, `δ(x_ij) = x_{i,j+1}` and `ta = α(a)t + δ(a)`. Let `D` be the classical
  left quotient division ring of `T`, and let `R = {x ∈ ∏_ℕ D : xₙ ∈ T for all but finitely many n}`.
  - *Facts about `T`.* `T` is simple and a left PID. For `c ∉ im α` we have `tT ∩ ctT = 0`, so `T` is not right Ore.
  - *`R` is reduced.* Hence `R` is right nonsingular and semiprime.
  - *`R` is right FPF.* This uses Kobayashi's criterion for semiprime rings (D. Herbera and P. Menal, *On rings whose
    finitely generated faithful modules are generators*, J. Algebra 122 (1989) 425–438, Thm 1.1).
    - `∏D` is regular, and it is the classical left quotient ring of `R`, because each `q ∈ ∏D` has the form
      `q = s⁻¹r` with `s, r ∈ ∏T` in each coordinate. So `R → ∏D` is a flat epimorphism.
    - Every essential right ideal of `R` contains the ideal `⊕ eₙD`, which is essential as a right ideal. Here `eₙ` is
      the `n`-th coordinate idempotent.
    - Let `I = Σ rᵢR` be a faithful finitely generated right ideal. At each coordinate `n`, pick a nonzero entry
      `cₙ`. Use the following lemma, proved by Jacobson density: in a simple ring `T` that is not left
      Artinian, if `T/Tc` has finite length then `1 = uc + wct` for some `u, w, t`. Off a finite set of coordinates,
      it gives `q₁, q₂ ∈ ∏D` with `q_jI ⊆ R` and `1 ∈ q₁I + q₂I`.
  - *`R` is not right Ore.* Let `s = (t, t, …)`, which is regular, and `r = (ct, ct, …)` with `c ∉ im α`. Suppose
    `rs′ = sr′` with `s′` regular. Then `t r′ₙ = c t s′ₙ` with `0 ≠ s′ₙ ∈ T` for almost all `n`. This contradicts
    `tT ∩ ctT = 0`. So `Q_cℓ(R)` does not exist.
  - *Agreement with Burgess.* `Q^r_max(R) = ∏D = Q^ℓ_cℓ(R)`.
  - *`R` is not left FPF.* Otherwise `R` would be right Ore, by the mirror image of Burgess's theorem.
- **Repair:** replace `Q_cℓ` by the classical left quotient ring. For a semiprime right FPF ring `R`, `Q^ℓ_cℓ(R)`
  exists and equals `Q^r_max(R)` (Burgess 1984, Thm 1.3).
- **Lean:** all sorry-free.
  - `FaithPage1984OQ6_false` (`DartLean/Slop/Counterexamples/FaithPage1984OQ6.lean`): a right nonsingular right FPF
    ring need not be right Ore. `FaithPage1984OQ6_semiprime_false`, in the same file, is the same statement with
    "semiprime" in place of "right nonsingular". The witness is the ring `R` above, built from Cohn's `T` (`R_100919`,
    `DartLean/Slop/Rings/R_100919/`); it is reduced, hence right nonsingular and semiprime.
  - Cohn's `T` and its failure of the right Ore condition: `DartLean/Slop/Rings/R_118/`, with
    `R_118.X_mul_ne_C_mul_X_mul` in `DartLean/Slop/Rings/R_118/RightOreFailure.lean`.
  - Burgess's theorem: `T_100737` (`DartLean/Slop/RingTheorems/T_100737.lean`), right FPF ∧ semiprime ⟹ left Ore.
  - `Q^r_max(R) = ∏D` is not formalized.
- **Published errata / prior reports:** none known.

## C. Faith, *Injective Modules and Injective Quotient Rings*, Lecture Notes in Pure and Applied Math. 72, Dekker 1982, Part II ("Injective quotient rings of commutative rings II"), Problems, Problem 4 (pp. 97–98)

- **Claim:** "Is every right FPF ring right slim in the sense that no infinite direct sum of copies of the same nonzero
  module can embed in R? All presently known right FPF rings are slim; and a right self-injective ring R is right FPF iff
  R is right slim. (This will appear in Ref. 22.)" Ref. 22 is Faith–Page's forthcoming book, published as *FPF Ring
  Theory*, LMS LN 88 (1984).
- **Status:** the sentence "a right self-injective ring R is right FPF iff R is right slim" is **false**: a right
  self-injective right slim ring need not be right FPF. (The "only if" direction is asserted without proof and is not
  addressed here.)
- **Counterexample.** `R = ∏_{n≥1} Mₙ(F)` with `F` a field, and `eₙ` the central idempotent of the `n`-th factor.
  - *Right self-injective:* a product of right self-injective rings.
  - *Right slim.*
    - Suppose `M ≠ 0` and `M^(ℕ)` embeds in `R_R`. Since `M ⊆ R` (up to isomorphism) and `eₙ` is central, `Meₙ ≠ 0`
      for some `n`.
    - `Meₙ` is a nonzero module over `Mₙ(F)`, so it contains a simple submodule `Sₙ`.
    - Then `M^(ℕ)eₙ ⊇ Sₙ^(ℕ)` embeds in `Reₙ = Mₙ(F)`, which has length `n` as a right module. That is impossible.
  - *Not right FPF:* `R` is von Neumann regular and has unbounded index of nilpotence (`Mₙ(F)` contains elements of
    nilpotency index exactly `n`). S. Page, *Regular FPF rings*, Pacific J. Math. 79 (1978) 169–176, Thm 9 (p. 175),
    says "A regular ring is left FPF iff it is left selfinjective of bounded index". The right-hand version is
    Faith–Page 1984, Thm 3.14A ("A regular ring is right FPF iff R is self-injective and of bounded index"). Directly:
    `∏ₙ Fⁿ` (row vectors) is a cyclic faithful right `R`-module that is not a generator.
- **Repair:** Faith–Page 1984, Thm 5.11A gives the corrected statement. For a ring that is self-injective on both sides:
  `R` is right FPF ⟺ `R` is right thin (finite width `D(R)`) and Morita equivalent to a right strongly bounded ring `S`
  with `D(S) = 1`. Thin is strictly stronger than slim: the ring above has `D(R) = ∞`.
- **Lean:** "not FPF" is formalized for `F = 𝔽₂` in the left-handed form: `not_P_79_left_R_100082` (`DartLean/Slop/Rings/R_100082/`, the ring `∏ₙ Mₙ(𝔽₂)`), used in
  `not_MP_6_P_79` (`DartLean/Slop/RingProperties/P_79/MetaRefutations.lean`). Products of self-injective rings are
  self-injective by `MP_6_P_80` (`DartLean/Slop/RingProperties/P_80/Meta.lean`). Both are sorry-free. The ring is
  isomorphic to its opposite via transpose. Slimness is not formalized.
- **Published errata:** none known.

## N. Ya. Komarnytskyi, "Kozzens–Faith problem on the countable ultrapowers of the Koifman–Cozzens V-domain" (Russian), Mat. Stud. 7 (1997) 3–26, Thm 24 (and Thm 22, last sentence)

- **Result:** Thm 24 (p. 21). Let `T = K[y; δ]` be the Koifman–Cozzens domain, where `K` is a universal differential
  field of characteristic 0 (DaRT `RING_000108`), and let `U` be a non-principal ultrafilter on `ℕ`. The theorem says
  that the ultrapower `T^U` is "a V-Bezout domain, not Noetherian on either side". The paper presents this as a positive
  answer to the V half of Problem (9) in J. Cozzens, C. Faith, *Simple Noetherian Rings*, Cambridge Tracts in Math. 69
  (1975), p. 114.
- **Status:** **false** in ZFC, formalized in Lean, sorry-free. For every non-principal ultrafilter `U` on `ℕ`, the
  ring `T^U` is a V-ring on neither side. The paper assumes CH (§3 preamble, p. 19). CH plays no role: the
  counterexample works in every model of ZFC. Case 1 of the proof of Thm 24 (countably generated left ideals) is
  correct.
- **Definitions:** in the paper, a V-ring is two-sided: every simple left module and every simple right module is
  injective.
- **Defect:** the last sentence of Thm 22 (p. 20) reads "every left ideal given by formula (*) is a maximal left ideal
  of A". Here (*) is the limit `{x : {β : x ∈ M_β} ∈ F}` of a family `(M_β)` of maximal left ideals along an
  ultrafilter `F`. The proof of Thm 22 shows only the converse: the relevant maximal left ideals have the form (*).
  The quoted sentence is unproved, and it fails for the limits used in Cases 2 and 3 of Thm 24 (pp. 22–23), which cite
  it to conclude that such a limit is maximal. With `I`, `f_E` and `b` as in the counterexample below, there is a
  family `(M_β)`, indexed by the finite sets `β ⊆ C*`, of principal maximal left ideals with `f_E ∈ M_β` for every `E
  ⊆ β` and `b ∉ M_β`: take `M_β = Ah_β` with `V(h_β) = C*(u + x_β)` and `x_β ∈ S_β`. Along any ultrafilter containing
  every cone `{β : β ⊇ E}`, the limit contains every `f_E`, hence `I`, and misses `b`. This limit is not maximal,
  because every maximal left ideal containing `I` contains `b`. A second step also fails: before the case split, the
  inference "b ∈ N ⟹ b = x·c_β for some β" is a non sequitur.
- **Counterexample** (ours). Let `C` be the field of constants of `K`. Put `A = T^U`, `K* = K^U` and `C* = C^U`. The
  ring `T` acts on `K` by `y·f = f′`, and `A` acts on `K*` coordinatewise. For an element `x` of `T` or `A`, let
  `V(x) = {f : x·f = 0}`.
  - *Dictionary in `T`.* Only Cozzens' two conditions on `K` are used: every nonconstant differential polynomial
    equation has a root in `K`, and every homogeneous linear differential equation of order ≥ 1 has a nonzero root in
    `K`.
    - (D1) `dim_C V(x) = deg x`. Proof: split off a right factor `y − f′/f`, which maps `K` onto `K` with kernel `Cf`.
    - (D2) `z` right-divides `x` if and only if `V(z) ⊆ V(x)`.
    - (D3) `Ta + Tb = T` if and only if `V(a) ∩ V(b) = 0`.
    - (D4) Every finite-dimensional `C`-subspace of `K` equals `V(x)` for some `x ∈ T` (Wronskian).
    - (D5) There is `τ ∈ K` with `τ′ = 1`, and `V(yⁿ) = span_C(1, τ, …, τⁿ⁻¹)`.
    - By Łoś's theorem, (D2), (D3) and the left Bezout property hold for `A` acting on `K*`. By (D4) applied in each
      coordinate, every internal subspace `∏_U V_n` with each `V_n` finite-dimensional equals `V(x)` for some `x ∈ A`.
  - *A family with the finite intersection property and empty intersection.*
    - Let `N = [n]_U`, `W = V(y^N) = ∏_U span(1, …, τ^{n−1})` and `u = [τⁿ]_U`. Then `u ∉ W`.
    - For `t ∈ C*`, define `ψ_t : W → C*` coordinatewise by `ψ_t(Σ_{j<N} λ_j τ^j) = Σ_{j<N} λ_j t^j`.
    - Any finite system `ψ_{t_i}(w) = c_i` with distinct `t_i` has a solution `w ∈ W`. This follows from the
      Vandermonde determinant in each coordinate and Łoś's theorem.
    - Since `|W| ≤ |C*| < 2^{|C*|}`, there is a function `c : C* → {0, 1}` such that no `w ∈ W` satisfies
      `ψ_t(w) = c(t)` for all `t ∈ C*`.
    - For finite `E ⊆ C*`, let `S_E = {w ∈ W : ψ_t(w) = c(t) for all t ∈ E}`. Each `S_E` is an internal coset
      `a_E + W_E`, where `W_E = {w ∈ W : ψ_t(w) = 0 for all t ∈ E}`. The sets `S_E` have the finite intersection
      property, and their intersection is empty.
  - *The left ideal.* For finite `E ⊆ C*`, let `F_E = C*(u + a_E) ⊕ W_E`, and choose `f_E ∈ A` with `V(f_E) = F_E`.
    Let `I = Σ_E A f_E` and `b = y^N`.
    - `b ∉ I`. Otherwise `b ∈ Ag` for some `g` with `V(g) = ⋂_i F_{E_i}` for finitely many `E_i`, so
      `⋂_i F_{E_i} ⊆ V(b) = W`. But `u + x ∈ ⋂_i F_{E_i}` for every `x ∈ S_{∪E_i}`, and `u + x ∉ W`.
    - Every maximal left ideal `M ⊇ I` contains `b`. Suppose not. Then `1 = m + rb` for some `m ∈ M` and `r ∈ A`. Put
      `X = V(m)`.
      - By (D3) in `A`, `X ∩ W = 0` and `X ∩ F_E ≠ 0` for every `E`.
      - Hence `X ∩ (u + W)` is a single point `u + x₀`, which does not depend on `E`.
      - Then `x₀ ∈ S_E` for every `E`, which contradicts the empty intersection.
    - Hence `0 ≠ b + I ∈ Rad(A/I)`, so `A` is not a left V-ring.
  - *Right side.* `T ≅ Tᵒᵖ` via `y ↦ −y`, and `(T^U)ᵒᵖ = (Tᵒᵖ)^U`. So `A` is not a right V-ring either.
  - *Consequences.* The class of left V-rings is not closed under ultrapowers, so it is not an elementary class.
    The V half of Cozzens–Faith Problem (9) has a negative answer. The PCI half was already answered negatively by
    R. F. Damiano, Proc. Amer. Math. Soc. 77 (1979) 11–14.
- **Repair:** none; the statement is false. Cor. 25, 26 and 28 rest on Thm 24 and lose their proofs.
- **Lean:** `not_komarnytskyi1997Thm24` (`DartLean/Slop/Counterexamples/Komarnytskyi1997Thm24.lean`), sorry-free. For
  every `R_108` parameter and every non-principal `𝒰`, the ring `T^𝒰` (`R_101119`, `DartLean/Slop/Rings/R_101119/`)
  is a V-ring on neither side (`not_P_75_left_R_101119`, `not_P_75_right_R_101119`). The `R_108` parameter assumes
  Cozzens' two conditions, which the paper's universal differential field satisfies. The formal proof is simpler than
  the argument above in three ways:
  - (D1), (D2) and the forward half of (D3) are not used. The proof needs only (D4) and the implication
    `V(a) ∩ V(b) = 0 ⟹ Ta + Tb = T`, which follows from Cozzens' second condition and the left PID property.
  - (D4) is proved by induction, with `x_{k+1} = (y − g′/g)·x_k` and `g = x_k·v_{k+1}`. No Wronskian or dimension
    count is needed.
  - The counting step `|W| ≤ |C*| < 2^{|C*|}` is replaced by a diagonal argument. Since `C` is infinite, there is an
    injection `ι : C[X] ↪ C`, and it induces an injection on germs. The function `c(ι q) = q(ι q) + 1`, defined
    coordinatewise, is realised by no `w = q ∈ W`.
- **Published errata / prior reports:** none known.

## A. K. Srivastava, *On Σ-V rings*, Comm. Algebra 39 (2011) 2430–2436, Lemma 2(b), Thm 5, Cor 6, Prop. 12

- **Result:** four statements.
  - Lemma 2(b): if `R` is right nonsingular and right q.f.d. relative to every simple module, then the maximal right
    ring of quotients `Q_max^r(R)` is a *finite* direct product of matrix rings over abelian regular self-injective
    rings.
  - Thm 5 restates Lemma 2(b) for right nonsingular right Σ-V rings.
  - Cor 6: a right nonsingular right Σ-V ring has bounded index of nilpotence.
  - Prop. 12 (p. 2435): "Let R be a right non-singular prime right Σ-V ring. Then R is a simple right Goldie ring."
    Its proof uses Cor 6. Together with Partial results (i)–(ii) below, Prop. 12 would answer Fisher's question for
    Σ-V rings: J. W. Fisher, "Von Neumann regular rings versus V-rings", *Ring Theory* (Proc. Oklahoma Conf. 1973),
    Lecture Notes Pure Appl. Math. 7, Dekker 1974, 101–119, Problem 3: "Are prime left V-rings primitive?".
- **Status:** Lemma 2(b), Thm 5 and Cor 6 are **false**. Prop. 12 has a **gap**: its proof rests on Cor 6, and the
  statement is neither proved nor refuted (see **The prime case**). All of this is informal, independently checked.
  The counterexample was derived by one LLM agent and re-checked by a second. The prime case was checked by an
  independent LLM referee and re-checked by two further agents. Nothing was checked by a human.
  - The counterexample also answers Srivastava's Problem 15 (p. 2435: "Does every exchange right Σ-V ring have bounded
    index of nilpotence?") **negatively** for unital rings.
  - The proof of the paper's own Thm 9 (a) ⟹ (b) (a regular right Σ-V ring has all prime factors artinian) goes
    through Cor 6, so that proof is invalid. The paper attributes the statement itself to Goursaud–Valette and to
    Baccella (1988).
- **Definitions:** as in the source (pp. 2430–2431). A ring is right Σ-V if every simple right module is Σ-injective,
  that is, every direct sum of copies of it is injective. A ring `R` is right q.f.d. relative to a module `M` if no
  cyclic right `R`-module contains an infinite direct sum of modules isomorphic to submodules of `M`. These match the
  standard definitions.
- **Defect:** the step in the proof of Lemma 2(b) that shows the type I_f product is finite (p. 2432). The cyclic
  pieces `C_{k,i}` (`1 ≤ i ≤ k`) have a simple quotient `S_k` that depends on `k`. Then `R/M ⊇ ⊕_k S_k^{(k)}`
  contradicts no q.f.d. condition: such a condition forbids only infinitely many copies of one simple module. In the
  counterexample, `S_k` is the simple `M_k(k)`-module. The same proof also says (p. 2432) "By part (a), the ring R is
  directly finite and hence so is the ring Q", and it excludes type II_f by the same argument with varying simple
  modules.
- **Counterexample:** let `k` be a field, and let
  `R = {(a_n) ∈ ∏_{n≥1} M_n(k) : a_n = λ·I_n for all large n, for some λ ∈ k}`. This ring is G. F. Birkenmeier,
  J. K. Park, S. T. Rizvi, *Extensions of Rings and Modules*, Birkhäuser 2013, Example 8.3.57 (from
  Armendariz–Birkenmeier–Park). It is used there as a semiprime non-PI ring all of whose prime factors are PI. Its use
  against Σ-V results is new here.
  - *`R` is von Neumann regular.* Take a quasi-inverse in each coordinate, using `λ⁻¹` or `0` on the tail. So `R` is
    an exchange ring and is right nonsingular.
  - *Every prime factor of `R` is simple artinian.* The set `I = ⊕_n M_n(k)` is an ideal with `R/I ≅ k`. Let `e_n` be
    the identity of `M_n(k)`, a central idempotent of `R`, and let `P` be a prime ideal. If `e_n ∉ P` for some `n`,
    then `1 − e_n ∈ P` and `R/P ≅ M_n(k)`. Otherwise `P ⊇ I` and `R/P ≅ k`.
  - *`R` is right Σ-V.* Let `S` be a simple right module and `P = ann S`. In a regular ring, `J ∩ P = JP` for every
    right ideal `J`. So every homomorphism `J → S^(ℕ)` kills `J ∩ P` and factors through `(J + P)/P ⊆ R/P`. The module
    `S^(ℕ)` is injective over the semisimple ring `R/P`. By Baer's criterion it is injective over `R`.
  - This is the argument that the paper itself gives for Thm 9 (b) ⟹ (c): a regular ring all of whose prime factors
    are artinian is right Σ-V (Goursaud–Valette, Baccella). So the paper is internally inconsistent: Thm 9 (b) ⟹ (c)
    applies to `R`, and Cor 6 then fails.
  - *`R` has unbounded index of nilpotence.* The finitely supported element whose `n`-th coordinate is a nilpotent
    Jordan block of size `n` has index `n`.
  - *`Q_max^r(R) = ∏_n M_n(k)`, an infinite product.* The ideal `I` is an essential right ideal. The ring
    `∏_n M_n(k)` is right self-injective and contains `R` as an essential submodule. This submodule is rational,
    because `R` is nonsingular. The ring `∏_n M_n(k)` is not a finite product of matrix rings over abelian regular
    rings, because such a product has bounded index.
- **Repair:** none known for Lemma 2(b), Thm 5 and Cor 6; they are false. For Prop. 12, see **The prime case**.
- **Lean:** none.
- **Published errata / prior reports:** none known for Lemma 2(b), Thm 5, Cor 6 or Prop. 12. For rings with local
  units, Problem 15 was first answered negatively by K. M. Rangaswamy, A. K. Srivastava, *Leavitt path algebras with
  bounded index of nilpotence*, J. Algebra Appl. 18 (2019) 1950185, Remark 2.9 (`M_∞(K)`). The arXiv preprint of
  Davvaz–Nazemian–Srivastava (see **Downstream citations**) claims a positive answer to Problem 15; the published
  version drops that claim.

### The prime case (Prop. 12)

Let `R` be a prime ring and `Q = Q_max^r(R)`. For such `R`, Prop. 12 says that `Q` is simple artinian. The proof of
Lemma 2(b) gets the required type I_f / II_f structure of `Q` from two steps. Neither is justified for prime `R`.

**Defect:**

- **(P1)** "By part (a), the ring R is directly finite and hence so is the ring Q" (p. 2432). The inference is
  unjustified. It fails for right nonsingular rings in general. Let `R = k⟨x, y⟩`. This ring is a domain, so it is
  directly finite. The right ideal `xR ⊕ yR` is essential and isomorphic to `R²`. So `Q_Q ≅ Q²`, and `Q` is not
  directly finite. This `R` is not a right Σ-V ring. So the example shows only that the step needs an argument that
  uses the Σ-V hypothesis; the paper gives none. Direct finiteness of `R` itself is correct (S. K. Jain,
  A. K. Srivastava, A. A. Tuganbaev, *Cyclic Modules and the Structure of Rings*, OUP 2012, Thm 6.22).
- **(P2)** The proof excludes type II_f by building independent cyclic right ideals `C_{ij} ⊆ R` (`1 ≤ j ≤ i`) with
  `C_{ij} ≅ C_{ik}`. It then asserts that there are maximal submodules `M_{ij}` with "C_{ij}/M_{ij} ≅ C_{ik}/M_{ik} for
  all i, j, k", puts `S_i = C_{i1}/M_{i1}`, and calls `R/⊕M_{ij} ⊇ ⊕_i S_i^{(i)}` "a contradiction". But `S_i` varies
  with `i`, and the q.f.d. condition relative to each simple module forbids only infinitely many copies of one fixed
  simple module. The same argument, applied to the type I_f product, yields a false conclusion (see **Defect**
  above).
- (P1) and (P2) are the same gap. In a prime right nonsingular ring, any two nonzero right ideals contain isomorphic
  nonzero cyclic right ideals. So a family `C_{ij}` as above exists whenever the right uniform dimension is infinite,
  and the faulty last step is exactly the open case. Choosing `S` first does not help. For a right ideal `N` and a
  simple module `S` with `P = ann S`, `Hom(N, S) ≠ 0 ⟺ N ⊄ P` (using Partial result (ii)), and nothing forces
  infinitely many of the `C_{i1}` to lie outside one `P`.

**Partial results:** let `R` be a right V-ring, and let `Z = Z(R_R)` be its right singular ideal.

- (i) **`Z` is contained in every maximal ideal.** Suppose `1 = a + z` with `a` in a proper ideal `I` and `z ∈ Z`.
  Then `r(a) ∩ r(z) = 0` and `r(z)` is essential, so `r(a) = 0`. Take a simple module `S` with `SI = 0`. For `s ∈ S`,
  the map `ar ↦ sr` extends to `R`, so `s = ta = 0` for some `t ∈ S`. So `S = 0`, a contradiction.
- (ii) **If `S` is a Σ-injective simple module and `P = ann S`, then `R/P` is a simple right Goldie ring.** The module
  `S` is a faithful Σ-injective `R/P`-module, so `R/P` has ACC on right annihilators (Faith's criterion). Suppose
  `R/P` had infinitely many independent right ideals `C_i`. Map each onto `S`. Then `S^{(ℕ)}` would be a direct
  summand of a cyclic module, which is impossible. So `R/P` is prime right Goldie. A nonzero ideal of `R/P` then
  contains a regular element `c`, and `RcR = R` in a right V-ring.
- **Every right Σ-V ring is right nonsingular.** In a right Σ-V ring, `SZ ≠ 0` would make `ann S` a maximal ideal not
  containing `Z`, contradicting (i). Hence `Z ⊆ J(R) = 0`.
- **For a prime right Σ-V ring: simple ⟺ right primitive ⟺ right Goldie ⟺ finite right uniform dimension.** The open
  case is a prime, right nonsingular, right Σ-V ring of infinite right uniform dimension.
- Every countable right V-ring is right Σ-V, because an injective module of cardinality `< 2^ℵ₀` is Σ-injective. The
  countable case is C. Megibben, "Countable injective modules are sigma injective", Proc. Amer. Math. Soc. 84 (1982)
  8–10, and the same proof gives `< 2^ℵ₀`. So the open case contains Fisher's question for countable rings.

### Downstream citations

- **S. K. Jain, A. K. Srivastava, A. A. Tuganbaev, *Cyclic Modules and the Structure of Rings*, OUP 2012.**
  Lemma 6.23, Thm 6.24 and Cor 6.25 repeat Lemma 2(b), Thm 5 and Cor 6 with the same proofs. They are **false** by the
  same ring. The proof of Thm 6.28 (1) ⟹ (2) goes through Cor 6.25 and is invalid. Prop. 6.30 repeats Prop. 12 with
  the same proof (gap). Thm 6.22 (a right Σ-V ring is directly finite) is unaffected: it has a short direct proof.
- **B. Davvaz, Z. Nazemian, A. K. Srivastava, "V-rings versus Σ-V rings", J. Algebra Appl. 18 (2019) 1950032**
  (checked against the 2nd-reading proof).
  - It restates Prop. 12 as Prop. 3.3 and uses it in the proof of Prop. 3.4 (1) ⟹ (2).
  - It says (p. 1950032-7) that right nonsingularity of prime right Σ-V rings would settle its Question 2 ("Is a
    prime right Σ-V ring right primitive?") "in view of [29, Theorem 5]". Thm 5 is false. Right nonsingularity does
    hold (Partial results (i)–(ii) above), but that does not settle the question.
  - The arXiv preprint (arXiv:1605.05009v1, the only arXiv version) instead claimed the prime case without the
    nonsingularity hypothesis (Thm 3.1, Cor 3.2), via Baccella's false Lemma 4.3 and steps (P1)–(P2). It also claimed
    Thm 3.4(2) ("an exchange right Σ-V ring has bounded index of nilpotence"), which the ring above refutes. The
    published version drops these claims.

## P. Sahandi, *Universally catenarian integral domains, strong S-domains and semistar operations*, Comm. Algebra 38 (2010) 673–683, Theorem 4.3 (6) ⟹ (1) (p. 682)

- **Result:** Thm 4.3 assumes `⋆̃-dim(D) < ∞`. Its implication (6) ⟹ (1) reads: if `D` is `⋆̃`-quasi-Prüfer, then
  every `(⋆, ⋆′)`-linked overring of `D` is `⋆̃′`-universally catenarian. Take `⋆ = ⋆′ = d`. Then `⋆̃-dim` is Krull
  dimension, `d`-quasi-Prüfer is quasi-Prüfer (the integral closure `D′` is Prüfer), and `d`-universally catenarian is
  universally catenarian (Sahandi, remark after Def. 3.1). Every overring is `(d, d)`-linked, including `T = D`. So the
  implication contains the statement "a finite-dimensional quasi-Prüfer domain is universally catenarian". This bears
  on `PROP_000132`.
- **Status:** **false** for `⋆ = d`.
- **Counterexample.** Let `k` be a field and `K = k(s,t)`.
  - Let `V₁` be a valuation ring of `K` with value group of rank 1, containing `k` and with residue field `k`. One choice:
    the DVR `K ∩ k⟦z⟧` for the embedding `s ↦ z`, `t ↦ z·g(z)` with `g ∈ k⟦z⟧` transcendental over `k(z)`.
  - Let `V₂` be the rank-2 `(ord_s, ord_t)` valuation ring, with residue field `k`. Its only proper overrings are
    `W = k[s,t]_{(s)}` and `K`.
  - Independence: `V₁V₂` is an overring of both rings, so it lies in `{V₁, K} ∩ {V₂, W, K}`. It is not `V₂` (different
    rank) and not `W` (residue field `k(t) ≠ k`), so `V₁V₂ = K`. Thus `V₁` and `V₂` are independent.
  - Let `T = V₁ ∩ V₂`. Then `T` is a Bézout domain with exactly two maximal ideals `M_i = 𝔪_{V_i} ∩ T`, and
    `T_{M_i} = V_i` (Gilmer, *Multiplicative Ideal Theory*, Thm 22.8). Hence `Spec T = {0, M₁, p₂, M₂}` with
    `p₂ = 𝔪_W ∩ T ⊂ M₂`, `ht M₁ = 1` and `ht M₂ = 2`. Also `p₂ ⊄ M₁`, because `T_{p₂} = W ⊉ V₁`.
  - Let `J = M₁ ∩ M₂`. Then `T/J ≅ k × k`. Let `R = k + J` be the preimage of the diagonal.
  - `R` is quasi-Prüfer. Take `u ∈ T` with `u ≡ (1, 0) mod J`. Then `u² − u ∈ J ⊆ R`, and `T = R + Ru`: if `t ≡ (a, b)`,
    then `t − b − (a − b)u ∈ J`. So `T` is finite over `R`, integrally closed and has the same fraction field, so
    `R′ = T` is Prüfer.
  - `R` is local of dimension 2 and catenary. By lying over and incomparability for `R ⊆ T`,
    `Spec R = {0, n₂ = p₂ ∩ R, J}`, and `M₁ ∩ R = M₂ ∩ R = J`. Here `n₂ ≠ 0` and `n₂ ≠ J`: if `J ⊆ p₂`, then
    `M₁ ⊆ p₂` or `M₂ ⊆ p₂`, which is impossible. So `Spec R` is a chain.
  - `R[x]` is not catenary. Let `P = ker(R[x] → T, x ↦ u)`, so `R[x]/P ≅ T`. `P` is an upper to zero, so `ht P = 1`.
    Let `Q₁` be the preimage of `M₁`, a maximal ideal. There is no prime strictly between `P` and `Q₁`, since `ht M₁ = 1`
    in `T`. So `0 ⊂ P ⊂ Q₁` is saturated of length 2. On the other hand, `0 ⊂ n₂[x] ⊂ J[x] ⊂ Q₁` is strict of length 3
    (`Q₁ ∩ R = J`, and `J[x]` is not maximal). Since `dim R[x] < ∞`, it refines to a saturated chain of length `≥ 3`.
- **Defect.** The proof of (6) ⟹ (1) says that `D_P` is quasi-Prüfer and `D_P ⊆ T_{Q₀}`, "we find that `T_{Q₀}` is a
  universally catenarian domain by [2]". Here [2] is A. Ayache, P.-J. Cahen, *Anneaux vérifiant absolument l'inégalité
  ou la formule de la dimension*, Boll. Un. Mat. Ital. B (7) 6 (1992) 39–65 (not seen by us). With `T = D` this is the
  false statement above. A. Ayache, M. Ben Nasr, O. Echi, N. Jarboui, *Universally catenarian and going-down pairs of
  rings*, Math. Z. 238 (2001) 695–731, quote the Ayache–Cahen result with an extra hypothesis. Their introduction,
  example (2), citing [6, Théorème 3.3], says that `(R, qf R)` is a universally catenarian pair when `R′` is Prüfer
  **and `R ⊆ R′` satisfies the altitude formula**. (The prime on `R′` is lost in the text extraction.) Their Thm 3.5 (iii)
  likewise requires "`R ⊆ R̄` satisfies the altitude formula" in addition to the pair being residually algebraic. Sahandi
  drops this hypothesis. For an integral extension the altitude formula amounts to `ht Q = ht(Q ∩ R)`, which fails for
  `M₁` above (`1 ≠ 2`). The same mechanism appears in print in A. Ayache, D. E. Dobbs, *Characterizations of the integral
  domains whose overrings are going-down domains*, Int. Electron. J. Algebra 16 (2014) 99–114, proof of Cor. 2.11(1):
  if `R[X]` is catenarian, then `ht_{R[u]} M′ = ht_R(M′ ∩ R)` for every `u ∈ R′` and maximal `M′` of `R[u]`.
- **Affected:** only (6) ⟹ (1). So (1) is no longer known to be equivalent to (2)–(6); (1) ⟹ (2) is trivial and still
  holds. (3) ⟹ (6) and (4) ⟺ (5) ⟺ (6) have independent proofs. (6) ⟹ (2), (3) still holds via (6) ⟹ (5) (each linked
  overring is `⋆̃′`-quasi-Prüfer) and Sahandi's Cor. 2.6 (`⋆̃`-quasi-Prüfer ⟹ `⋆̃`-stably strong S-domain).
- **Repair:** remove (1) from the list of equivalent conditions. For `D` itself, correct substitutes are:
  - Sahandi's own Thm 4.1, (7) ⟹ (1), which adds going-down and cites D. F. Anderson, A. Bouvier, D. E. Dobbs,
    M. Fontana, S. Kabbaj, *On Jaffard domains*, Expo. Math. 6 (1988) 145–175, Thm 1.13;
  - A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*, Adv. Math. 72 (1988) 211–238,
    Thm 6.2: a going-down domain is universally catenarian ⟺ `R′` is an LFD Prüfer domain;
  - the same paper's Thm 6.1: if `R ⊆ T` is integral, `T` is universally catenarian, and `ht q₁ = ht q₂` whenever
    `q₁ ∩ R = q₂ ∩ R`, then `R` is universally catenarian.

  So a finite-dimensional quasi-Prüfer `D` is universally catenarian if `D_P ⊆ (D_P)′` satisfies the altitude formula
  for every `P`. We have not checked a repaired form of (1) for proper overrings.
- **Verification:** informal. Checked by an independent LLM referee and re-derived by a second agent; not by a human.
- **Lean:** not formalized. The counterexample is described in the module docstring of
  `DartLean/Slop/RingTheorems/T_101197/QuasiPruferUC.lean`. The false statement had been used as a lemma there and has been removed.
- **Published errata:** none found.


## C. Faith, *Algebra: Rings, Modules and Categories I*, Grundlehren 190, Springer 1973, Exercises for Chapter 7, Exercise 3A (p. 363)

- **Result:** "3 A. (Boyle [71]) A ring R is said to be right PCI if every cyclic module C ≇ R is injective. A ring
  R is right QI if every quasinjective module is injective. Prove that every right Noetherian right PCI ring is
  right hereditary. Moreover, for a left Noetherian, left hereditary ring, the following are equivalent: (1) right
  Noetherian right PCI; (2) right hereditary right QI; (3) right hereditary right V-ring. In this case, the ring is
  either semisimple, or a right Ore domain." Faith's [71] is A. K. Boyle's Ph.D. thesis (Rutgers, 1971).
- **Status:** **false**: (2) ⟹ (1) and (3) ⟹ (1) fail. The last sentence is false read as a consequence of (2)
  or (3), and true read as a consequence of (1). The first sentence and (1) ⟹ (2), (3) are not affected.
  (3) ⟹ (1) is formalized in Lean; (2) ⟹ (1) is informal.
- **Definitions:** Faith's, as quoted. A right V-ring is a ring over which every simple right module is injective.
- **Defect.** Boyle's published version (A. K. Boyle, *Hereditary QI-rings*, Trans. Amer. Math. Soc. 192 (1974)
  115–120, Corollary 10, p. 119) assumes that `R` is not semisimple, and (2) and (3) there require `R` to be a
  right Ore domain: "Suppose R is not semisimple. Then the following conditions on a left noetherian, left
  hereditary ring R are equivalent: (1) R is a right noetherian, right PCI-ring. (2) R is a right hereditary,
  right QI-ring, right Ore domain. (3) R is a right hereditary, right noetherian V-ring which is a right Ore
  domain." The exercise drops these hypotheses. Without them, matrix rings over a non-Artinian PCI domain satisfy
  (2) and (3) but not (1).
- **Counterexample:** `S = M₂(D)`, with `D = 𝔽̄₂[t, t⁻¹; φ]` the twisted Laurent polynomial ring over the
  algebraic closure of `𝔽₂` with `φ` the Frobenius (Cozzens' PCI domain, DaRT `RING_000109`).
  - `D` is left PCI (J. H. Cozzens, C. Faith, *Simple Noetherian Rings*, Cambridge Tracts in Math. 69, CUP 1975,
    Example 5.22, p. 95), and right PCI since `t ↦ t⁻¹` gives `D ≅ Dᵒᵖ`. By R. F. Damiano, *A right PCI ring is
    right Noetherian*, Proc. Amer. Math. Soc. 77 (1979) 11–14, Theorem 1, `D` is then Noetherian and hereditary
    on both sides. It is a V-ring on both sides. It is a domain and not Artinian.
  - Being Noetherian, hereditary, a V-ring and a QI-ring are Morita invariant, so `S` is left and right
    Noetherian, left and right hereditary, and a right V-ring: `S` satisfies the hypotheses and (3). `D` is right
    QI (Boyle 1974, Theorem 7), so `S` also satisfies (2).
  - `S` is not right PCI. By Damiano's Theorem 1 (p. 11), a right PCI ring is semisimple or a domain. `S` is
    not a domain (`e₁₁ e₂₂ = 0`) and not semisimple (`D` is not Artinian). A direct check: `e₁₁S` is a cyclic
    right module, not `≅ S` (else `S ≅ S ⊕ S`, impossible for a Noetherian ring). If it were injective, then
    `S = e₁₁S ⊕ e₂₂S` with `e₁₁S ≅ e₂₂S` would be right self-injective and right Noetherian, hence QF and Artinian.
  - So `S` satisfies (2) and (3) but not (1), and is neither semisimple nor a domain.
- **Repair:** Boyle's Corollary 10, quoted above. Its printed proof of (1) ⟹ (2) reads "follows from Theorem 7
  and Corollary 10", a self-reference that presumably means Corollary 9.
- **Lean:** formalized sorry-free in `dart-lean`: `DartLean.R_100266.not_faith_algebraI_ex_7_3A` (the equivalence
  (1) ⟺ (3) fails under the exercise's hypotheses) and `DartLean.R_100266.not_P_147_right_matrix_R_109`, in
  `DartLean/Slop/Rings/R_100266/Def.lean`. A related corrected statement, for Noetherian domains (right PCI ⟺ right hereditary and right V), is `T_100198`.
- **Published errata / prior reports:** none known.

## H. Tsutsui, *On one-sided ideal structure of rings in which every proper ideal is prime*, JP J. Algebra Number Theory Appl. 64(1) (2025) 1–10 (doi:10.17654/0972555525001), Theorems 6, 7 and 8 (p. 9)

- **Result:** Definitions, p. 8: "A prime ring R is called right bounded if every essential right ideal contains a nonzero
  two-sided ideal. It is called fully right bounded if every prime image of R is right bounded." P. 9: "A ring R is called
  strongly prime if every nonzero two-sided ideal of R contains a finitely generated left ideal whose right annihilator is
  zero." **Thm 6:** "A fully prime right bounded ring R is semiprimitive and every right ideal I of R is idempotent."
  **Thm 7:** "A right Goldie fully prime right bounded ring R is simple Artinian." **Thm 8:** "Let R be a fully prime right
  bounded ring. Then R is simple if and only if R is strongly prime." Fully prime (every proper ideal is prime) is
  `PROP_000017`; right Goldie, simple and simple Artinian are `PROP_000086` (right), `PROP_000003` and `PROP_000004`. Rings
  have 1. Thm 7 is presented as a generalization of W. D. Blair, H. Tsutsui, *Fully prime rings*, Comm. Algebra 22 (1994)
  5389–5400, Thm 3.4 (fully prime, right **fully** bounded, right Noetherian ⟹ simple Artinian).
- **Status:** Thm 7, Thm 8 ("strongly prime ⟹ simple") and the second claim of Thm 6 are **false**. Formalized in Lean.
  With "fully right bounded" in place of "right bounded" (the notion Tsutsui defines on p. 8 but never uses), all three
  theorems are **true** and the printed proofs go through (see **Repair**; informal, independently checked). With that
  hypothesis Thm 7 is Blair–Tsutsui's Thm 3.4 with right Goldie in place of right Noetherian. As printed, the
  semiprimitivity claim of Thm 6 is not decided: X is semiprimitive, and the printed proof of that claim also uses the
  AR-property.
- **Defect:** p. 8: "By Propositions 3.5.25 and 3.5.38 in Rowen [*Ring Theory* I, 1988], a prime right bounded ring
  satisfies the right AR-property" (p. 6: an ideal P has the right AR-property if I ∩ P = IP for every right ideal I).
  Rowen's numbered results are correct: 3.5.25 (p. 406) gives only that a left bounded prime ring is *almost bounded* (an
  essential submodule of a faithful f.g. module is faithful), and 3.5.38 (p. 413) is a criterion: A has Rowen's AR-property
  (L ∩ Aⁱ ⊆ AL for some i, the same as Tsutsui's for idempotent A) if AN̄ = 0 for an essential N̄ ≤ M̄ (M̄ f.g.) forces
  AⁿM̄ = 0; Tsutsui uses the right-hand mirror. To apply it one passes to R/Ann(M̄), over which M̄ is faithful: if that ring
  is prime and almost bounded then N̄ is faithful over it, so A ⊆ Ann M̄ and AM̄ = 0. Boundedness of R says nothing about
  these factor rings. Rowen's bridging sentence ("'Almost bounded' implies the AR-property because of the next result",
  §3.5, p. 413) suppresses this, and read literally (no Noetherian hypothesis is stated) it is false: see **AR-property**
  below. Thm 6's proof uses the AR-property to get I = I², Thm 7 follows from Thm 6, Thm 4 (right Goldie, right ideals
  idempotent and ideals linearly ordered ⟹ simple, which is correct) and the remark on p. 9 that a simple right bounded
  ring is Artinian, and Thm 8's proof uses Thm 6 for aᵢR = (aᵢR)²; the remaining steps of Thm 8 (Tominaga, Math. J. Okayama Univ. 18 (1976), Thm 1) are correct.
- **Counterexample:** X = Rᵒᵖ, where R is the following ring.
  - D₁ = ℚ. For n ≥ 1: Bₙ = A₁(Dₙ) = Dₙ[yₙ][zₙ; d/dyₙ], the first Weyl algebra over Dₙ with yₙ, zₙ commuting with Dₙ and
    zₙyₙ − yₙzₙ = 1; it is a simple Noetherian domain, so it has a quotient division ring Dₙ₊₁ = Frac Bₙ. Put R₀ = ℚ,
    Rₙ = Rₙ₋₁ ⊕ Iₙ with Iₙ = Bₙyₙ (Rₙ₋₁ ⊆ Dₙ ⊆ Bₙ ⊆ Dₙ₊₁), and R = ⋃ Rₙ. Rₙ is a ring: Iₙ is a left ideal of Bₙ,
    IₙRₙ₋₁ ⊆ Iₙ because yₙ commutes with Dₙ, and Iₙ ∩ Dₙ = 0 (y-degree).
  - **Ideals.** If J ≠ 0 is an ideal of Rₙ then IₙJBₙ is a nonzero ideal of the simple ring Bₙ, so J ⊇ IₙJIₙ ⊇ Iₙ. Hence the
    ideals of R are exactly 0 ⊊ ⋯ ⊊ P₂ ⊊ P₁ ⊊ R with Pⱼ = ⊕_{m≥j} Iₘ and R/Pⱼ ≅ Rⱼ₋₁. R and every Rⱼ are domains, so every
    proper ideal is prime: **R is fully prime and not simple**, and so is X.
  - **Absorption.** For 0 ≠ g ∈ Rₙ₋₁, g is a unit of Dₙ ⊆ Bₙ, so Iₙg = Bₙgyₙ = Iₙ. Hence every nonzero left ideal Rg of R
    (g ∈ R_N) contains I_m for all m > N, so contains P_{N+1}. So any two nonzero left ideals meet: **R is a left Ore domain,
    hence left Goldie**, and every essential (indeed every nonzero) left ideal contains a nonzero ideal: **R is left
    bounded**. For X: right Goldie, fully prime, right bounded, a domain (so strongly prime in Tsutsui's sense: Xa has zero
    right annihilator for a ≠ 0), not simple, so not simple Artinian. This refutes Thm 7 and Thm 8.
  - **Thm 6.** Let g = y₁ ∈ I₁ ⊆ P₁ and L = Rg (a right ideal of X). Every product of two elements of L is rgsg with
    rgs ∈ P₁, so L² ⊆ P₁g, and g = pg with p ∈ P₁ would force p = 1 ∈ P₁. So L² ≠ L.
  - **AR-property.** In X, the right ideal I = Rg has I ∩ P₁ = I but IP₁ = P₁g ∌ g, so Tsutsui's p. 8 sentence is false.
    Since I₁² = I₁ (B₁ is simple) and the only ideals containing y₁ are P₁ and R, P₁² = P₁, so even Rowen's L ∩ Aⁱ ⊆ AL
    fails. R is left bounded prime, hence almost bounded by Rowen 3.5.25, so Rowen's p. 413 sentence fails as literally
    stated.
  - The proper factor rings R/Pⱼ ≅ Rⱼ₋₁ (j ≥ 2) are not left bounded: R₁ = ℚ + A₁(ℚ)y₁ has ideals 0, I₁, R₁, and its
    essential left ideal R₁y₁² contains neither I₁ nor R₁. This is exactly the hypothesis the AR-property argument needs.
- **Repair:** with "fully right bounded" in place of "right bounded", the AR-property holds for a fully prime ring (each
  R/Ann M̄ is prime and right bounded, hence almost bounded, so Rowen 3.5.38 applies with n = 1), and the proofs of Thms 6–8 go
  through (informal; independently checked by an LLM referee).
- **Lean (sorry-free):** `DartLean/Slop/Counterexamples/Tsutsui2025.lean`: `DartLean.not_tsutsui_thm6` (with I
  idempotent read as `I * I = I` for `I : Ideal Rᵐᵒᵖ`), `DartLean.not_tsutsui_thm7`, `DartLean.not_tsutsui_thm8`, witness
  `R_101715ᵐᵒᵖ`. Tsutsui's definitions are `DartLean.IsRightBounded` (`DartLean/Slop/Injectivity/BoundedRing.lean`) and
  `DartLean.IsStronglyPrimeT`. The ring is `DartLean.R_101715` (`DartLean/Slop/Rings/R_101715/`; Lean starts D, B, y, I, P
  at index 0, so Lean's `P S j` is P_{j+1} above), with A₁ over a division ring in
  `DartLean/Slop/OreExtension/WeylDivisionRing.lean`.
- **Published errata / prior reports:** none known.

### Downstream citations

- **H. Tsutsui, *Rings in which every left ideal is idempotent and the set of ideals is linearly ordered*, RIMS workshop
  report (2025):** Props 4 and 5 restate Thms 7 and 8 without proof. Both are false by the same counterexample.

## P. M. Cohn, A. H. Schofield, *Two examples of principal ideal domains*, Bull. London Math. Soc. 17 (1985) 25–28, §2 (pp. 25–26)

- **Result / Claim:** "Then RₙΣₙ is a simple principal ideal domain, by the result quoted above" (Cohn, *The divisor group of a fir*,
  Thm 6.6), and hence "R_Σ, as the union of an ascending chain of simple principal ideal domains is a simple Bezout domain; as
  localization of R it is a right fir, hence a principal right ideal domain. However, R_Σ is not left principal". DaRT relevance: PROP_3 (simple), PROP_66
  (principal ideal ring), PROP_67 (Bezout).
- **Status:** the published right Bézout and principal right ideal domain claims are false. Simplicity and left Bézout
  hold by the repair below. The ring is a right fir, fails right Ore, and is neither a left fir nor left hereditary.
  It is neither a V-ring nor a max ring on either side. The element y is a nonunit atom and 1 ∉ R_Σy + yR_Σ.
  The proofs are informal and independently checked for the core Ore obstruction.
- **Setting:** R = k⟨X, y, zᵢ (i ∈ ℤ) | yzᵢ = zᵢ₋₁⟩, Rₙ the free algebra on X ∪ {y, zₙ}, Σ the full matrices over R totally coprime to
  y and all zᵢ, Σₙ = Σ ∩ M(Rₙ).
- **Defect:**
  1. *Wrong citation.* Thm 6.6 applies to Σ(Rₙ; {y, zₙ}), the full matrices over Rₙ totally coprime to y, zₙ **in Rₙ**. Σₙ is strictly
     smaller: P = [[y, zₙ],[t, s]] (t, s ∈ X) is a full matrix atom over Rₙ not stably associated to y or zₙ, so P ∈ Σ(Rₙ; {y, zₙ}); but
     over R, P = diag(y, 1)·[[1, zₙ₊₁],[t, s]] (as zₙ = yzₙ₊₁), so P ∉ Σ.
  2. *The stages are not Bezout.* Let Pₙ = RₙΣₙ and δ: Rₙ → Pₙ ⊗_k Pₙ the derivation with δ(y) = 1 ⊗ 1, δ = 0 on X ∪ {zₙ}; it extends
     to Pₙ (w ↦ [[w, δw],[0, w]] inverts Σₙ). If yPₙ + zₙPₙ = dPₙ with y = de, zₙ = df, then d is not a unit (else 1 = y(u + zₙ₊₁v)
     in R_Σ makes y a unit), yet projecting δ(y) = δ(d)e + dδ(e) and 0 = δ(d)f + dδ(f) to the free right Pₙ-module
     (Pₙ/dPₙ) ⊗_k Pₙ gives T·f = 0, T·e = 1̄ ⊗ 1, forcing d to be a unit. So Pₙ is not right Bezout.
  3. y is a non-unit of R_Σ (asserted in the paper; true: the y-adic N-value of each free algebra Rₘ vanishes on Σₘ and extends to the
     free field, Cohn 2006 Thm 7.10.2). So the paper's claims "each RₙΣₙ is a PID" and "y is a non-unit" are inconsistent, and the
     route "union of simple PIDs ⟹ simple Bezout" fails.
- **Repair (simplicity and left Bezout):** avoid the stages entirely and work in C = R_Σ.
  1. For a fresh x ∈ X and a left prime pair (p, q) not involving x, the derivation δ_x (δ_x(x) = 1 ⊗ 1, δ_x = 0 on the other
     generators) extends to C and shows px − q is a unit or an atom.
  2. If w is a non-unit of C, then C/yC is a subquotient of C/wC (y-adic N-values on the free algebras Rₘ; the inclusions Rₘ ⊂ Rₘ₊₁
     are honest, being restrictions of the automorphism z ↦ yz of k⟨X⟩ ∗ k[y^{±1}] ∗ k⟨z⟩).
  3. So in step 1, px − q is a unit: otherwise it is an atom similar to y, and the twisted module with x acting as [[x, θ],[0, x]] forces
     C/(yC + Cy) = 0, contradicting 1 ∉ Cy + yC.
  4. Simple: for c ≠ 0, cx − tc lies in CcC and is a unit by step 3. Left Bezout: C is a right fir, so right pan-ACC gives maximal right
     factors, and the mirror of step 3 applies.
  Then Cy is a maximal left ideal with 1 ∉ Cy + yC, so C is neither a left V-ring nor a left max ring.
- **Right Ore obstruction:** the nonzero principal right ideals z₀C and z₁C have zero intersection. At any finite stage
  Pₙ for n ≥ 1 the y-adic N-values of z₀ and z₁ are n and n−1, and the N-value is nonnegative on nonzero stage images.
  Thus z₀ cannot left-divide z₁. If h is any common left factor, write z₀ = hu and z₁ = hv at a common stage.
  The derivation with δ(zₙ) = 1 ⊗ 1 and δ(y) = δ(X) = 0 extends to Pₙ. Applying it to yⁿzₙ = hu
  and projecting modulo hPₙ in the first tensor factor gives ȳⁿ ⊗ 1 = π(δ(h))u. If ȳⁿ ≠ 0, a linear
  functional on the first factor gives a left inverse of u. This makes u a unit in the domain C, contradicting
  the nondivisibility. Hence yⁿ ∈ hPₙ and yⁿ⁺¹C ⊊ yⁿC ⊆ hC. Since yⁿ⁺¹ still left-divides both elements,
  no maximal common left factor exists. The right 2-fir property would make z₀C + z₁C principal if their
  intersection were nonzero. The principal sum would give a maximal common left factor, so the intersection
  is zero. A different counterexample to Beauregard’s universal question is obtained by a directed union of
  Cohn charts that splits one residual generator into two fresh retained atoms at each step. The residual right
  cyclic quotients have a descending suffix lattice and satisfy ACC, while the residual principal left ideals
  form a strict ascending chain. This gives both Ore conditions and right principality, with failure of left principality.

### Downstream citations

- **P. M. Cohn, *Right principal Bezout domains*, J. London Math. Soc. (2) 35 (1987) 251–262, first of the two closing examples:**
  "L is the direct limit of the rings Lₙ generated by y, zₙ which are Bezout (as the rational hulls of the firs k⟨y, zₙ⟩); hence L is a
  Bezout domain". This is the same stage argument for the same ring; the derivation argument of Defect 2 applies to Lₙ in the same way.
- **P. M. Cohn, *The Rational Hull of a Semifir*, J. London Math. Soc. (2) 35 (1987) 263–275, Theorem 5.6(iii):**
  the base k⟨y,zᵢ | yzᵢ = zᵢ₋₁⟩ is an ascending union of the free algebras k⟨y,zₙ⟩. In its rational hull the
  same stage N-value and derivation argument applies because the denominators protect y and each zᵢ.
  The hull is a semifir and the same two principal right ideals have zero intersection, contrary to right Bézoutness.
- **P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP (2006), notes to §7.11:** reports the 1985 result as proved.

## J. H. Cozzens, *Simple principal left ideal domains*, J. Algebra 23 (1972) 66–75, §II (pp. 68–69) and Lemma 3(c) (p. 74); reprinted in J. Cozzens and C. Faith, *Simple Noetherian Rings*, Cambridge Tracts in Math. 69, CUP 1975, §3 (pp. 53–56)

- **Result / Claim:** §II builds a triple `(E, ρ, δ)` and concludes, by Theorem 1, that `E[t; ρ, δ]` is a simple principal
  left ideal domain that is not right Noetherian. The construction rests on the flat assertion (p. 69): "Also note that
  x₀ and x₀² ∉ E. (See [1].)", where [1] is P. M. Cohn, *Quadratic extensions of skew fields*, Proc. London Math. Soc. (3)
  11 (1961). Cozzens–Faith (1975) reprint the construction verbatim, as the example for their Theorem 3.15 (= Cozzens'
  Theorem 1), with the same sentence on p. 56, citing "Cohn [61a]". DaRT relevance: `RING_000118` (*a simple, left
  principal, right non-Noetherian domain*) was cited to this paper (`CITE_000384`) for `PROP_000003` (simple); DaRT
  records the error as `ERR_000013`.
- **Status:** **false.** `x₀ ∈ E`, `δ` is inner on `E`, and the ring `E[t; ρ, δ]` built in §II is **not simple**.
  Theorem 1 (= Cozzens–Faith Thm 3.15) itself is not affected; only the triple built to satisfy its hypotheses fails.
  Formalized in Lean, sorry-free.
- **Construction (as printed).** `F` a commutative field of characteristic 0; `k = F(t_{in} : i ≥ 0, n ≥ 1)`;
  `σ(t_{in}) = t_{i,n+1}`; `D = k[Y; σ]` (`Ya = σ(a)Y`) and `K` its left quotient field; `xᵢ := t_{i1}Y`, which embeds
  the free algebra `F⟨x₀, x₁, …⟩` in `K` (Jategaonkar); `ρ(t_{0n}) = −t_{0n}`, `ρ(t_{in}) = t_{i+1,n}` (`i ≥ 1`), `ρ(Y) = Y`;
  `δ(a) = ρ(a)x₀ − x₀a`; `E` is the subfield of `K` generated over the base field by the `xᵢ` (`i ≥ 1`) and the
  brackets `[xᵢ, x₀] = ρ(xᵢ)x₀ − x₀xᵢ` (`i ≥ 1`).
- **Defect.** `x₀ ∈ E`. `E` is a subfield, so it contains `rⱼ := xⱼx₁⁻¹ = t_{j1}/t_{11}`,
  `r₂' := (x₁x₂)(x₁x₁)⁻¹ = t_{22}/t_{12}` and `gⱼ := [xⱼ, x₀](x₁x₁)⁻¹`. With `sₙ := t_{0,n+1}/t_{1,n+1}`, the brackets
  `[x₁, x₀] = (t_{21}t_{02} − t_{01}t_{12})Y²` and `[x₂, x₀] = (t_{31}t_{02} − t_{01}t_{22})Y²` give the linear system
  `g₁ = r₂s₁ − s₀`, `g₂ = r₃s₁ − r₂'s₀` over `E`, with determinant `Δ = r₃ − r₂r₂' = (t_{31}t_{12} − t_{21}t_{22})/(t_{11}t_{12}) ≠ 0`.
  Cramer's rule gives `s₀ = (r₂g₂ − r₃g₁)Δ⁻¹ ∈ E`, hence `x₀ = t_{01}Y = s₀·x₁ ∈ E`.
  - Then `δ` is the inner `ρ`-derivation of `E` determined by `x₀ ∈ E`, so hypothesis (c) of Theorem 1 fails at
    `m = 0`, `n = 1`, `x = x₀`.
  - Directly: `s := t + x₀` satisfies `s·a = ρ(a)·s` for all `a ∈ E`, so `R·s` is a nonzero proper two-sided ideal. This
    is exactly the obstruction Cozzens himself records on pp. 66–67 for commutative coefficient fields ("If δ is an inner
    ρ-derivation of k determined by x ∈ k, then one easily checks that the principal left ideal of R = k[t; ρ, δ],
    R(t + x), is two-sided and nontrivial").
  - The only place the false claim is used is the proof of Lemma 3(c) (p. 74). Assuming `x ∈ E` makes `δ` inner on
    `im ρᵐ`, the proof derives `ρᵐ⁺¹(α)(x₀ − x) = (x₀ − x)ρᵐ(α)` and says "contradicting (b)". Hypothesis (b) forces
    `x = x₀`, which is a contradiction only if `x₀ ∉ E`.
  - Root cause: `x₀ ∉ E` is a free-field fact (Cohn 1961, §6, where the `xᵢ` generate a free field). In Jategaonkar's
    embedding the `xᵢ` generate only a free *algebra*, and the subfield of `K` they generate is much smaller: already
    `xⱼx₁⁻¹ ∈ k`. Re-choosing `E` inside the same ambient does not help: for `D = k[Y; σ]` and `ρ` as above, every
    `ρ`-derivation of `D` is inner (informal).
- **Repair:** fixed by P. M. Cohn, *A construction of simple principal right ideal domains*, Proc. Amer. Math. Soc. 66
  (1977) 217–222, §5 (p. 221), which builds the example "where R itself is simple (cf. [4, pp. 53–61])", [4] being
  Cozzens–Faith, over a genuine free field. `K` is the universal field of fractions of the free algebra `k⟨x_{ij} : i, j ≥ 1⟩`
  (`k` of characteristic 0), `α(x_{ij}) = x_{i+1,j}`, `δ(x_{ij}) = x_{i,j+1}`. Then `αδ = δα`, `δ` is not inner on `im αᵐ`
  for any `m` (an element of `K` involves only finitely many `x_{ij}`), and `α` is not onto, so `K[t; α, δ]` is a simple
  principal right ideal domain that is not left principal. Cozzens' left-handed ring is its opposite. Cohn's *Correction*,
  Proc. Amer. Math. Soc. 77 (1979) 40, repairs Lemma 2 / Theorem 4 of the 1977 paper and does not affect the §5 example.
  Cohn repeats the construction in *Skew Fields*, CUP 1995, Ch. 2 Notes, Exercise 8 (p. 91), "(see Cozzens and Faith [75],
  Cohn [77])". He never says that Cozzens' construction fails. DaRT now cites Cohn 1977 §5 for `RING_000118` (`CITE_000710`).
- **Lean:**
  - Cozzens' construction and its failure: `DartLean/Slop/Counterexamples/Issue188/`.
    `DartLean.Issue188.R_118.x_zero_mem_Efield` (`x₀ ∈ E`), `DartLean.Issue188.R_118.deltaE_eq_inner`,
    `DartLean.Issue188.R_118.X_add_C_innerElt_mul_C` (`(t + x₀)a = ρ(a)(t + x₀)`) and
    `DartLean.Issue188.not_P_3_R_118` (not simple), all sorry-free, standard axioms only.
  - Cohn's repair: `DartLean/Slop/Rings/R_118/`, over the free field built in `DartLean/Slop/FreeField/`.
    `DartLean.R_118.instIsSimpleRing` (from `DartLean.OrePoly.isSimpleRing_of_not_inner`) and `DartLean.P_3_R_118`,
    sorry-free, standard axioms only.
- **Published errata / prior reports:** none known. There is no corrigendum to Cozzens 1972 or to Cozzens–Faith 1975, the
  MathSciNet review (MR320045) is silent, and K. R. Goodearl's review of Cozzens–Faith, Bull. Amer. Math. Soc. 83 (1977)
  211–214, lists errors only in Chapters 1–2. Cohn 1977 replaces the construction without flagging it. Reported to DaRT as
  dart_data [issue #188](https://github.com/rschwiebert/dart_data/issues/188).

## H. Matsumura, *Commutative Algebra*, 2nd ed., Benjamin/Cummings 1980, (34.B), p. 258 (last sentence), on the ring of (14.E)

- **Result / Claim:** "The ring A of (14.E) is a G-ring which is not u.c." This is stated without proof. (14.E) (pp. 98–99)
  is Nagata's catenary, not universally catenary local domain, and begins "Let k be a field", with no hypothesis on the
  characteristic. DaRT relevance: `RING_000135` (Stacks 02JE, the same ring over `ℚ`) has `PROP_000135`
  (quasi-excellent), and through it `PROP_000133` (G-ring), recorded from the same claim as repeated on Wikipedia
  (*Excellent ring*, "A quasi-excellent ring that is not excellent"). DaRT records the error as `ERR_000012`.
- **Status:** **false** as stated. If `k` is a perfect field of characteristic `p > 0` (e.g. `𝔽_p`), `A` is not a G-ring,
  hence not quasi-excellent, for every admissible `z`. Formalized in Lean, sorry-free. The claim holds when `char k = 0`;
  that case is formalized for `k = ℚ` and informal for other fields of characteristic 0. For imperfect `k` of
  characteristic `p` the entry makes no claim.
- **Construction (14.E).** `S = k⟦x⟧`; `z = Σ_{i≥1} aᵢxⁱ ∈ S` algebraically independent over `k(x)`;
  `z_j = (z − Σ_{i<j} aᵢxⁱ)/x^{j−1}`; `R = k[x, z₁, z₂, …] ⊂ S`; `𝔪 = (x)`, `𝔫 = (x − 1, z)`; `B` the localization of `R` at
  the complement of `𝔪 ∪ 𝔫`; `A = k + rad(B)`.
- **Defect.**
  - `B` is finite over `A`, and the G-ring property passes to finitely generated algebras (Matsumura, Th. 77; Stacks 07PV)
    and to localizations. So if `A` were a G-ring, then so would be `D := R_𝔪 = B_{𝔪B}`.
  - `D` is a DVR with uniformizer `x`, completion `k⟦x⟧` and fraction field `F = k(x, z)`. Its generic formal fibre is
    `k((x))` over `F`.
  - This fibre is not geometrically regular. Let `L = F(x^{1/p}, z^{1/p})` and `w_r = Σ_m a_{pm+r}^{1/p} xᵐ ∈ k⟦x⟧` for
    `r < p` (here `k` perfect is used). Then `z = Σ_{r<p} xʳ w_rᵖ`, so `n = z^{1/p} ⊗ 1 − Σ_{r<p} x^{r/p} ⊗ w_r` in
    `L ⊗_D k⟦x⟧` satisfies `nᵖ = 0`. And `n ≠ 0`, because `z^{1/p} ∉ F(x^{1/p})`, i.e. `z ∉ Fᵖ[x]`: clear denominators into
    `k[x][z]` and apply `∂/∂z`, which kills `Fᵖ[x]` but not `z`. So `L ⊗_D D^∧` is not reduced.
  - This is the mechanism of the example given in the same section a few lines earlier (a characteristic-`p` DVR whose
    fraction field is purely inseparable under the completion's, so it is not a G-ring). In characteristic 0 every field
    extension is separable, and the argument does not apply.
- **Repair:** add the hypothesis `char k = 0`. Then `R` is a G-ring: a prime `P ∌ x` has `R_P` a localization of `k[x, z]`,
  and `R_𝔪` is a DVR of characteristic 0, a G-ring by Stacks 07QS. Hence `B` is a G-ring (localization). `A ⊆ B` is
  finite and `rad(B)` lies in the conductor, so `A` is a G-ring.
- **Lean:**
  - The counterexample: `DartLean/Slop/Counterexamples/Issue185/P_135.lean`.
    `DartLean.Issue185.not_P_133_R_135_of_perfectRing` and `DartLean.Issue185.not_P_135_R_135_of_perfectRing` (any perfect
    `k` of characteristic `p > 0`, any admissible `z`); `DartLean.Issue185.not_forall_P_135_R_135` (instance `k = 𝔽₂`).
    Sorry-free, standard axioms only.
  - The characteristic-0 case: `DartLean.P_133_R_135` (`DartLean/Slop/Rings/R_135/P_133.lean`, `k = ℚ`, any admissible
    `z`), via `DartLean.R_135.isGrothendieckRing_A`. Sorry-free, standard axioms only.
- **Published errata / prior reports:** none known in the literature. Nagata (*Local Rings*, 1962, Appendix, Example 2) and
  Stacks 02JE make no G-ring or excellence claim about this ring; the claim is Matsumura's. The remark does not appear in
  the parts of Matsumura, *Commutative Ring Theory*, CUP 1986 that were checked (a text search for "G-ring" and
  "universally catenary"). Wikipedia repeats the claim. Reported to DaRT as dart_data [issue #185](https://github.com/rschwiebert/dart_data/issues/188).

### Downstream citations

- **Wikipedia, *Excellent ring*, section "A quasi-excellent ring that is not excellent":** repeats the claim that Nagata's
  example is a G-ring, with no restriction on the field.

## G. Puninski and R. Wisbauer, *Σ-injective modules over left duo and left distributive rings*, J. Pure Appl. Algebra 113 (1996), 55–66, Lemma 2.7 and Corollaries 2.9–2.11, pp. 58–59

- **Result / Claim:** Corollary 2.9 (p. 59) has two parts, both instances of Lemma 2.7. Part (1) says that a principally
  injective left module over a left distributive ring is distributive over its endomorphism ring. Part (2) deduces left
  distributivity of the ring from distributivity over the endomorphism ring and cogeneration of every principal left
  quotient. Corollary 2.10(1) applies part (2) to a faithful module, and Corollary 2.11 takes that module to be the ring:
  “Every right p-injective right distributive ring is left distributive. Every right p-injective right uniserial ring is
  left uniserial.” DaRT relevance: the first sentence is an implication between `PROP_000095` (principally injective)
  and `PROP_000104` (distributive), refuted by the opposite of `R_102239`.
  [Journal article](https://doi.org/10.1016/0022-4049(95)00153-0).
- **Status:**
  - **false**: the distributivity assertions in both parts of Lemma 2.7 and of Corollary 2.9, in Corollary 2.10(1), and
    in the first sentence of Corollary 2.11. The ring counterexample (c) to Corollaries 2.10(1) and 2.11 is formalized
    in Lean, sorry-free; the build passes. The module counterexamples (a) and (b) to the two parts of Lemma 2.7 and
    Corollary 2.9 are informal, independently checked.
  - **true, proof repaired**: the second sentence of Corollary 2.11 (uniserial rings) has a direct proof, and the
    classification step in Theorems 4.2–4.3, which rests on Corollary 2.9, has a corrected proof. Both are informal,
    independently checked.
- **Definitions:** For a left module $M$, the paper writes $S=\operatorname{End}_R M$ with endomorphisms acting
  on the right. A module is distributive if its submodule lattice is distributive. It is principally injective if
  every map $Rr\to M$ extends to $R\to M$. Cogeneration of $R/Rr$ means its maps to $M$ separate its points.
- **Defect:**
  - *Lemma 2.7.* Remark 2.1 gives an order-reversing bijection between the two lattices of annihilator-closed
    submodules. Lemma 2.7 invokes self-duality of distributivity and closure of the cyclic submodules on the side
    being tested. But the join of two closed submodules is the double annihilator of their sum, and closure of the
    cyclic submodules alone does not identify this join with their ordinary sum. Both parts already fail for
    $N={}_RR$, where the conclusions are exactly those of Corollary 2.9.
  - *Corollaries 2.10 and 2.11.* Corollary 2.10 correctly obtains cogeneration. By right principal injectivity the left
    annihilator of the right annihilator of $r$ is $Rr$, so for $s\notin Rr$ some $t$ satisfies $rt=0$ and $st\ne0$.
    For a faithful $M$, choose $m$ with $stm\ne0$; the map $x+Rr\mapsto xtm$ separates $s+Rr$ from zero. The gap is
    the appeal to Corollary 2.9(2) to pass from this separation to distributivity. Corollary 2.11 then takes
    $M={}_RR$.
- **Counterexample:** (a) and (b) refute parts (1) and (2) of Lemma 2.7 and Corollary 2.9; (c) is a ring refuting
  Corollaries 2.10(1) and 2.11.

  **(a) Part (1)** (informal, independently checked). Let $R$ consist of the eventually constant
  binary sequences with pointwise operations.
  Its lattice of ideals is distributive. Partition the natural numbers into three infinite blocks $B_1,B_2,B_3$.
  Let $M$ consist of the binary sequences eventually constant on each block whose three eventual values sum to
  zero in $\mathbf F_2$. This is an $R$-module. Each principal ideal of the Boolean ring $R$ is a direct summand,
  so $M$ is principally injective. For $f\in\operatorname{End}_R M$, the singleton projections force
  $f(m)_j=s_jm_j$ for a fixed scalar $s_j$ at each coordinate, since $M$ contains each singleton vector.
  Applying $f$ to the indicator of $B_1\cup B_2$ forces $s$ to be eventually constant on both blocks with the
  same value. Testing $B_1\cup B_3$ forces the same value on the third block. Thus $s\in R$, and every such
  multiplier acts on $M$. Consequently $S=R$. Modulo the finitely supported sequences, $M$ is the
  two-dimensional even-parity plane, acted on through the eventual-value map $S\to\mathbf F_2$. Its three lines
  give a nondistributive submodule lattice in this quotient of $M_S$.

  **(b) Part (2)** (informal, independently checked). Take $R=\mathbf F_2[x,y]/(x,y)^2$ and $M=\bigoplus_L R/L$, with $L$ running
  through the three lines in $\mathfrak m=(x,y)$. These are all the proper nonzero principal ideals. Each $R/L$
  is a summand of $M$, and $R$ itself embeds diagonally into $M$ since the lines intersect in zero. This
  verifies cogeneration of every principal quotient, including the zero quotient. Write $e_L\in S$ for the
  summand projection. Every $S$-submodule $U$ decomposes as $\bigoplus_L Ue_L$. Each $Ue_L$ is stable under
  $e_LSe_L\cong\operatorname{End}_R(R/L)\cong R/L$, whose regular module has the three-element ideal chain of
  $\mathbf F_2[\varepsilon]/(\varepsilon^2)$. The coordinate map $U\mapsto(Ue_L)_L$ is injective and preserves
  ordinary sums and intersections. Hence $M_S$ is distributive. The three lines in $\mathfrak m$ give a diamond
  of ideals in $R$. Although $M$ is faithful, $R$ fails the additional principal-injectivity hypothesis of
  Corollary 2.10 because the annihilator of any of the lines is $\mathfrak m$, whose annihilator is again $\mathfrak m$.

  **(c) Corollaries 2.10(1) and 2.11** (formalized in Lean as `R_102239`, see **Lean**). $R$ is a left distributive,
  left principally injective ring with a quotient $B$ whose right ideals contain a diamond. Then $R^{\mathrm{op}}$
  refutes Corollary 2.11 in its printed orientation. Its faithful regular left module refutes Corollary 2.10(1),
  since the endomorphisms act on that module by right multiplication.

  **The quotient.** Let $K=\mathbb Q(s_i\mid i\in\mathbb Z)$ with algebraically independent $s_i$, let
  $D=\mathbb Q(s_i\mid i\ge0)$, and let $\sigma$ shift each $s_i$ to $s_{i+1}$. Put $B=D\oplus De$ with
  $e^2=0$ and $ed=\sigma(d)e$. Elements outside $De$ are units, and every nonzero $he$ generates $De$ on
  the left. Thus $B$ is left uniserial. On the right $(he)B=h\sigma(D)e$. The generators $e,s_0e,(1+s_0)e$
  give three distinct lines over $\sigma(D)$ in the same plane, hence a right-ideal diamond.

  **The coordinates.** Set $F=\mathbb Q(s_i\mid i\ne-1)$, so $K=F(s_{-1})$. Let $O_v$ range over the
  valuation rings at the monic irreducibles of $F[s_{-1}]$ and at infinity. Their intersection is $F$,
  since a nonconstant rational function has a pole. Also $F\cap D(s_{-1})=D$ by transcendence of $s_{-1}$
  over $F$. Thus for $c\in D$, membership of $\sigma^{-1}(c)$ in every $O_v$ is equivalent to $c\in\sigma(D)$.

  In the skew Laurent series division ring $Q=K((t;\sigma^{-1}))$, use left coefficients and $tk=\sigma^{-1}(k)t$.
  For each $v$, let $V=V_v$ consist of zero, all series of positive order, and all series of order zero with
  constant coefficient in $O_v$. Orders add, and order-zero leading coefficients multiply as in $K$. Thus
  $V$ is a subring, and $q\in V$ or $q^{-1}\in V$ for every $q\in Q^\times$. Put $C_v=V\ltimes(Q/V)$,
  using the additive quotient as a $V$-bimodule and the product $(a,m)(b,n)=(ab,an+mb)$.

  Each $C_v$ is left uniserial. For $a\ne0$, its principal left ideal generated by $(a,m)$ is $Va\oplus(Q/V)$,
  since right multiplication by $a$ on $Q/V$ is surjective. A generator $(0,m)$ gives $0\oplus Vm$.
  Comparing $pq^{-1}$ and $qp^{-1}$ for nonzero representatives $p,q\in Q$ orders the principal left
  ideals of $V$ and likewise the cyclic left submodules of $Q/V$. Comparability of all principal left ideals
  orders arbitrary left ideals as well.

  Write $\ell$ and $r$ for left and right annihilators. Principal injectivity on the left means
  $r(\ell(x))=xC_v$, by applying the extension property to the map $ux\mapsto uy$ for $y\in r(\ell(x))$.
  To check it, first take $x=(a,m)$ with $a\ne0$. Then $(0,a^{-1}+V)$ kills $x$ on the left, so
  $y=(d,n)\in r(\ell(x))$ gives $z=a^{-1}d\in V$. Left multiplication by $a$ on $Q/V$ is surjective,
  so choose $u$ with $au=n-mz$. Then $y=x(z,u)$. For $x=(0,q+V)\ne0$ use $q^{-1}\in V$.
  Since $(q^{-1},0)x=0$, any $y=(d,p+V)\in r(\ell(x))$ has $d=0$ and $q^{-1}p\in V$.
  Thus $y=x(q^{-1}p,0)$. The case $x=0$ and the inclusion $xC_v\subseteq r(\ell(x))$ are immediate.

  **Right multiples detected by all coordinates.** The map $j_v(d+he)=(d,ht^{-1}+V_v)$ embeds $B$ in $C_v$.
  Indeed, $D\subset F\subset O_v$, $t^{-1}d=\sigma(d)t^{-1}$, and $ht^{-1}$ has negative order for $h\ne0$.
  For nonzero $h,k\in D$, membership of $j_v(ke)$ in $j_v(he)C_v$ requires $kt^{-1}-ht^{-1}z\in V_v$ for
  some $z\in V_v$. Multiplying on the left by $th^{-1}$ shows $\sigma^{-1}(k/h)-z\in th^{-1}V_v\subset V_v$,
  hence $\sigma^{-1}(k/h)\in V_v\cap K=O_v$. Conversely that scalar itself works as $z$.
  It follows that if $j_v(d)\in j_v(b)C_v$ for every $v$, then $d\in bB$. For $b=he\ne0$ membership forces
  the constant term of $d$ to vanish, and for $d=ke\ne0$ the pole test gives $k/h\in\sigma(D)$. The cases
  $b=0$, $b$ a unit, and $d=0$ follow directly.

  **The ring.** Repeat each $C_v$ countably often, embed $B$ diagonally by $j(b)_{v,n}=j_v(b)$, and let
  $R=j(B)+\bigoplus_{v,n}C_v$ inside the product. The common diagonal value outside finitely many coordinates
  is unique and gives a unital surjection $R\to B$. Pulling back the right-ideal diamond proves failure of
  right distributivity.

  For $x,y\in R$, choose $s,t,u$ with $sx=ty$ and $(1-s)y=ux$, first in $B$ for their eventual values and then
  in each exceptional coordinate. Each choice is possible by left comparability, taking $s=1$ when $x$ is
  a left multiple of $y$ and $s=0$ otherwise. Finite changes of the diagonal coefficients give solutions in $R$.
  For left ideals $H,J,L$ and an element $x+y\in H$ with $x\in J$ and $y\in L$, its multiples by $s$ and
  $1-s$ therefore lie in $H\cap L$ and $H\cap J$, respectively. Their sum proves left distributivity.

  Finally, suppose $\ell_R(x)y=0$. Testing annihilators supported at each single coordinate $i$ and using
  principal injectivity of that coordinate gives $y_i\in x_iC_v$. Write $b,d\in B$ for the eventual values of
  $x,y$. Each valuation has a copy outside the exceptional set, so $j_v(d)\in j_v(b)C_v$ for every $v$.
  The preceding test gives $d=bz$ in $B$. Patch $j(z)$ at the exceptional coordinates using solutions of
  $x_i z_i=y_i$ to obtain $y\in xR$. This proves left principal injectivity of $R$.

  **The failed separator.** The Lean argument uses $a=j(e)$ and $b=j(s_0e)$. A separating
  coefficient $c$ would give $bc\in aR$ and $a(1-c)\in bR$ by principal injectivity. If the eventual value
  of $c$ is $d+he$, the first membership forces $s_0\sigma(d)\in\sigma(D)$, hence $d=0$. The second
  then forces $1\in s_0\sigma(D)$, which contradicts $s_0\notin\sigma(D)$.
- **Repair:** no corrected form of the false distributivity assertions is known. The two surviving results have the
  following proofs (both informal, independently checked).

  **Corollary 2.11, second sentence.** If $A$ is right uniserial and right principally injective, the
  right annihilators $r(a)$ and $r(b)$ are comparable. Their left annihilators $Aa$ and $Ab$ are consequently
  comparable by principal injectivity. Incomparable left ideals would contain elements generating incomparable
  principal left ideals, so $A$ is left uniserial.

  **Classification step (Theorems 4.2–4.3, pp. 63–64).** The left distributive case of Theorem 4.2
  uses Corollary 2.9 to apply Lemma 3.7 to an indecomposable Σ-injective module $E$. Here $E$ is injective.
  Write $S=\operatorname{End}_R E$ and identify $E_S$ with $\operatorname{Hom}_R(R,E)_S$ by evaluation at $1$.
  For a left ideal $A$, let $H(A)$ be the maps vanishing on $A$. Then $H(A+B)=H(A)\cap H(B)$, and
  $H(A\cap B)=H(A)+H(B)$. Indeed, for $f\in H(A\cap B)$, the rule $a+b\mapsto f(a)$ on $A+B$ is
  well defined. Extend it to $h:R\to E$ by injectivity. Then $h\in H(B)$ and $f-h\in H(A)$.
  Thus the image of $H$ is a distributive sublattice under the ordinary operations, as it is a lattice image
  of the dual of the distributive left-ideal lattice.

  Every finitely generated $S$-submodule $\sum_{i=1}^n f_iS$ equals $H(\bigcap_i\ker f_i)$. Indeed, any
  $g$ vanishing on this common kernel factors through the image of $(f_1,\ldots,f_n):R\to E^n$.
  Extend the induced map from that image to $E^n\to E$ by injectivity. Its restrictions to the coordinates
  express $g$ as a sum of postcompositions of the $f_i$. For arbitrary submodules $U,V,W$ and
  $z\in U\cap(V+W)$, write $z=v+w$ with $v\in V,w\in W$ and apply distributivity in the image of $H$
  to $zS,vS,wS$. This gives $z\in(U\cap V)+(U\cap W)$.

  An indecomposable injective has local endomorphism ring, so Remark 2.6(2) makes $E_S$ uniserial. The nonzero
  submodules $r^\perp=\{e\in E:re=0\}$ therefore have nonzero finite intersections. Corollary 2.5 gives DCC on
  these intersections by Σ-injectivity. This supplies the input to Lemma 3.7 used in Theorem 4.2 and hence in
  Theorem 4.3's classification. Corollary 2.11 assumes only principal injectivity, which provides neither of the
  two extensions used in this repair.
- **Lean:** `DartLean/Slop/Rings/R_102239/Properties.lean`, sorry-free; the build passes. `DartLean.R_102239` is
  counterexample (c), built from the Ore fraction division ring of skew power series and all coefficient valuation
  subrings containing the tail field.
  - `DartLean.P_95_left_R_102239`, `DartLean.P_95_right_R_102239`: `P_95` (principally injective) holds on both sides.
  - `DartLean.P_104_left_R_102239`: `P_104` (distributive ideal lattice) holds on the left.
  - `DartLean.not_P_104_right_R_102239`: `P_104` fails on the right.

  Counterexamples (a) and (b), the uniserial proof and the Theorem 4.2–4.3 repair are not formalized.
- **Published errata / prior reports:** F. Gholami, Z. Habibi and A. Najafizadeh, *On the generalized principally
  injective modules*, Bull. Korean Math. Soc. 61 (2024), 301–315, §5, pp. 313–314, discuss this paper in a section
  titled “A correction.” Remarks 5.5(2) and 5.6(2) propose an extension condition on the diagrams in Lemma 2.7(1)
  and on cyclic submodules in Corollary 2.9(1). The Boolean example satisfies even this condition. For
  $u:Rm\to M$, the singleton projections force $u(m)$ to vanish off the support of $m$. Its even-parity block
  pattern is therefore either zero or the pattern of $m$: every nonzero pattern has exactly two nonzero blocks.
  Hence $u(m)$ has either finite support or finite difference from $m$. Multiplication by a finite or cofinite
  indicator agrees with $u$ on $m$ and extends it to all of $M$. The 2024 paper restates direction (2) in
  Lemma 5.3(2) and Corollary 5.4(2) and proposes no change to it. Its correction addresses the extension
  hypothesis and leaves the lattice step above unresolved. No standalone corrigendum to the 1996 article was
  located. [Published correction discussion](https://doi.org/10.4134/BKMS.b220786).

### Downstream citations

- G. Puninski, R. Wisbauer and M. F. Yousif, *On p-injective rings*, Glasgow Math. J. 37 (1995), 373–378,
  proof of Corollary 4.2, p. 377, invokes the distributive ring implication from Corollary 2.10 of the 1994
  preprint. The corresponding statement in the final 1996 publication is Corollary 2.11. The downstream
  corollary has an independent proof under its stronger hypotheses. In a right duo, right principally injective
  ring, the right annihilator $r(a)$ is two-sided, so its left annihilator is a two-sided ideal too. By the
  principal double-annihilator identity, that left annihilator is $Ra$. Every left ideal is a sum of such
  principal ideals, so the ring is also left duo. In Corollary 4.2 the ring is completely right principally
  injective, so Theorem 4.1 makes the two-sided ideal lattice distributive. That lattice is now the ideal
  lattice on each side.
  [Journal article](https://doi.org/10.1017/S0017089500031657).

## P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, §7.6, Theorem 7.6.10(iii), p. 464

- **Result / Claim:** Theorem 7.6.10 (R a semifir, U its universal field of fractions, p ∈ U), part (iii): "If A and B
  are left full admissible matrices for p, then we can pass by a full operation λ′ from A to an admissible matrix A″
  and by a full operation ρ′ from B to an admissible matrix B″ such that A″ and B″ are stably biassociated." Not used
  by DaRT.
- **Status:** false. The statement is false as printed, and also false with the two operations swapped between A and B.
  The proof on pp. 464–465 proves the two-sided version: A is changed by a full λ′ and then a full ρ′, and B by a full
  ρ′ and then a full λ′. That version is the one stated in Cohn, Proc. London Math. Soc. (3) 44 (1982), Theorem
  4.7(iii), and in *Free Rings and their Relations*, 2nd ed. (1985), Theorem 7.6.10(iii), p. 429, as "by full
  operations λ′, ρ′ from A to … A″ and from B to … B″". Informal, independently checked.
- **Definitions:** (§7.6, pp. 455–456) A ∈ ʳRᵐ⁺¹ is admissible for p if Au = 0 has a unique solution over U with
  u₀ = 1, and that solution has u_∞ = p. The denominator is A without its first column. λ replaces A by PA and ρ
  replaces A by AQ*, where Q* is bordered (its first and last rows are those of the identity), in both cases with the
  result again admissible for p. λ′ and ρ′ are the inverse operations: "cancelling a left or a bordered right factor
  from A". An operation is full if P or Q* is full, that is, square with inner rank equal to its size. "Stably
  biassociated" is stable association with a bordered transforming matrix. By Proposition 7.6.2, stably biassociated
  matrices have stably associated denominators.
- **Defect:** Theorem 7.6.10(iii) says A″ comes from A by a single full λ′ and B″ comes from B by a single full ρ′.
  The proof first applies λ′ to A and ρ′ to B (Lemma 7.6.7). It then cancels the common left factor of (P′, B′), which
  is a λ′ on B′, and the bordered right factor of (A′; Q′*), which is a ρ′ on A′.
- **Counterexample:** R = k⟨x,y⟩ (a fir), p = 1, A = [[−1, y, 0], [0, −y, 1]], B = (−1, 1).
  - *Admissible and left full.* Au = 0 forces u = (1, y⁻¹, 1), and den A = [[1,0],[−1,1]]·diag(y,1) is invertible
    over U. B has u = (1, 1) and den B = (1). Columns 0 and 2 of A form diag(−1,1), so A is left full. B is left full.
  - *A full λ′ on A leaves its denominator associated to diag(y,1).* Suppose A = P·A″. Then P is 2×2 full and
    den A = P·den A″. den A is a matrix atom, because its torsion module is R/yR and y is an atom (FIRL p. 195: Tor-simple
    ⇔ matrix atom). So P or den A″ is a unit. If den A″ were a unit, then A″ = den A″·(den A)⁻¹·A would have first
    column den A″·(−y⁻¹, −1)ᵀ ∉ R². So den A″ is a non-unit.
  - *A full ρ′ on B is trivial.* A full bordered Q* with B = B″Q* is 2×2, so Q* = I and B″ = B.
  - *Conclusion.* If A″ and B″ were stably biassociated, then den A″ ⊕ I would be associated to (1) ⊕ I, which is
    invertible. So den A″ would be invertible, a contradiction.
  - *Swapped orientation.* A = (−y, y), B = (−1, 1), both left full and admissible for 1. A full ρ′ on A is trivial
    (bordered 2×2 means Q* = I). A full λ′ on B is trivial ((−1,1) = c·(b₀,b₁) forces c to be a unit). The denominators
    (y) and (1) are not stably associated.
- **Repair:** state (iii) as in 1982 and 1985: one can pass from A by a full λ′ followed by a full ρ′ to A″, and from B
  by a full ρ′ followed by a full λ′ to B″, with A″ and B″ stably biassociated. This is exactly what the printed proof
  shows. In the first counterexample, a ρ′ with Q* = 1 ⊕ y ⊕ 1 takes A to A₁ = [[−1,1,0],[0,−1,1]], and the comaximal
  relation (1,1)·A₁ = (−1,1)·[[1,0,0],[0,0,1]] shows that A₁ and B are stably biassociated. Part (iv) and its proof
  ("B admits no non-trivial operations λ′ or ρ′") already use the two-sided form.
- **Lean:** none.
- **Published errata / prior reports:** none known. The 1982 and 1985 statements are correct (two-sided).
### Downstream citations
- P. M. Cohn, Proc. London Math. Soc. (3) 44 (1982), Proposition 5.3, p. 27: its proof applies Theorem 4.7(iii) in the
  one-sided form ("By further full operations λ′ applied to A′, and ρ′ applied to B′, we pass to admissible matrices
  A″ and B″ which are stably biassociated"). That step is unjustified. FIRL Exercise 7.7.3 (p. 470) asks for the same
  argument. Whether Proposition 5.3 itself holds was not checked.
- FIRL Theorem 7.7.4 (p. 470) cites (iii) in the two-sided form. Its step "B = B″Q*" omits the λ′ on B's side, but the
  conclusion survives: den B = D·den B″·Q̃ with all factors square, so den B″ is invertible over K.

## P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, §4.3, p. 238 (example after the definition of "absolute" and "persistent")

- **Result / Claim:** "if E is a commutative field extension of k, then the tensor ring E_k⟨X⟩ (defined in Section
  2.4) for X ≠ ∅ is an absolute fir if and only if E is a regular field extension of k (recall that E/k is a regular
  extension if E ⊗_k F is an integral domain for all commutative field extensions F/k), and a persistent fir if and only
  if E is algebraic over k." The same sentence is in *Free Rings and their Relations*, 2nd ed. (1985), §4.3, p. 205.
  Not used by DaRT.
- **Status:** false. The "only if" of the persistence clause fails: E_k⟨X⟩ is a persistent fir for every commutative
  field extension E of k. The absolute-fir clause is correct. The whole sentence is correct for the free E-algebra
  E⟨X⟩ = E ⊗_k k⟨X⟩, which may be the ring intended. Informal, independently checked.
- **Definitions:**
  - p. 238: a property is *persistent (over k)* "if it holds for R ⊗ k(t), where t is a central indeterminate".
  - The tensor ring K_k⟨X⟩ is defined in §2.5, p. 134 ("the tensor K-ring over X (with base field k)") on the bimodule
    "V = (K° ⊗_k K)^(X)" (p. 137). So E_k⟨X⟩ = E ∗_k k⟨X⟩: the elements of X centralize k but not E. This differs from
    the free E-ring E⟨X⟩ of p. 135, where cxᵢ = xᵢc.
- **Defect:** for transcendental E, the ring E ⊗_k k(t) is a principal ideal domain rather than a field. The
  coproduct of firs over a field is still a fir, so persistence does not force E to be algebraic.
- **Counterexample:** E = k(s), s transcendental over k, X ≠ ∅, F = k(t).
  - *Base change.* −⊗_k F preserves coproducts of k-algebras (it is left adjoint to restriction), so
    E_k⟨X⟩ ⊗_k F ≅ (E ⊗_k F) ∗_F F⟨X⟩.
  - *E ⊗_k F is a PID.* E ⊗_k F = (k[t]∖0)⁻¹ E[t] is a localization of the PID E[t]. It is not a field: t − s divides no
    nonzero element of k[t].
  - *Both factors are firs.* E ⊗_k F is a PID, F⟨X⟩ is a free algebra, and both are faithful F-rings.
  - *Coproduct theorem.* By Cohn, *Skew Fields* (CUP 1995), Theorem 5.3.9, p. 222 ("The coproduct of a family of firs
    over a field is a fir"), E_k⟨X⟩ ⊗_k k(t) is a fir. So E_k⟨X⟩ is a persistent fir, but E is not algebraic over k.
  - *Cohn's own later statements agree.* Cohn, Proc. London Math. Soc. (3) 50 (1985), p. 99, says that "any skew field
    K which is a k-algebra is a persistent fir over k". Proposition 3.8 (p. 101) says that a coproduct over a skew field
    K, matrix algebraic over k, of persistent semifirs is a persistent semifir, "and a corresponding result … holds for
    persistent firs". Applied with K = k, R = E, S = k⟨X⟩, it gives the same conclusion.
- **Repair:** "… E_k⟨X⟩ (X ≠ ∅) is an absolute fir if and only if E/k is regular, and it is a persistent fir for every
  E." The original equivalence holds for the free E-algebra E⟨X⟩ = E ⊗_k k⟨X⟩. If E is algebraic, then E ⊗ k(t) =
  E(t), and E(t)⟨X⟩ is a fir. If E is transcendental, then A = E ⊗ k(t) is not a field, and for a non-unit a ≠ 0 in A
  and x ∈ X, the right ideal aA⟨X⟩ + xA⟨X⟩ is not principal although ax = xa, so A⟨X⟩ is not a 2-fir. This is the case
  Cohn notes on p. 240 for E[x].
- **Lean:** none.
- **Published errata / prior reports:** none known.

## P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, §7.11 (localization of firs and semifirs): Lemma 7.11.3 (p. 503), Theorem 7.11.4 (p. 504), Theorem 7.11.7 (p. 507), Exercise 7.11.12

- **Result / Claim:** DaRT relevance: `PROP_000093` (fir) and `PROP_000015` (semifir) for localizations of free algebras.
  - Lemma 7.11.3: "Let R be a semifir and Σ a factor-inverting set of matrices over R. Given any matrix X ∈ ᵐRⁿ, there
    exists T ∈ GL(R_Σ) such that XT is a matrix over R whose non-zero columns are right R_Σ-linearly independent."
  - Theorem 7.11.4: "Let R be a semifir and Σ any set of full matrices over R. Then the universal localization R_Σ is
    again a semifir."
  - Theorem 7.11.7: "Let R be a fir and Σ a factor-inverting set of matrices. Then R_Σ is a fir."
  - Exercise 7.11.12: "Let R be a Sylvester domain with a homomorphism to an Hermite ring. Show that the set Σ of all
    matrices inverted is factor-complete and R_Σ is a Sylvester domain."
- **Status:** all four are false. The hypothesis needed is *factor-complete*, as in P. M. Cohn, W. Dicks, *Localization in
  semifirs II*, J. London Math. Soc. (2) 13 (1976) 411–418, Theorem 1. The counterexample to 7.11.4 and 7.11.7 is
  Bergman's and was published there. Informal, independently checked. The argument for Exercise 7.11.12 also relies on
  Bergman's theorem on projectives, cited below.
- **Definitions:**
  - *Factor-inverting* (§7.5, p. 447): a multiplicative set Σ of full matrices such that "for any square matrices A, B such
    that AB ∈ Σ, A is invertible over R_Σ".
  - *Factor-complete* (p. 501): the same for rectangular factors: if AB ∈ Σ, then A can be completed to an invertible
    square matrix over R_Σ. A factor-complete set is factor-inverting.
  - An *Hermite ring* (§0.4) has IBN, and its stably free modules are free.
- **Defect:** the proof of Lemma 7.11.3 reaches (X, 0) = (Y, 0)C, with C invertible over R_Σ of size N ≥ n and Y with fewer than
  n columns, and stops ("which proves the result"). This gives X and Y the same column space. It does not give an n × n
  matrix T with XT = (Y, 0): the complement of the column space is only stably free. Theorem 7.11.4 uses the lemma, and
  Theorem 7.11.7 uses Theorem 7.11.4. Cohn and Dicks (p. 412) point out the same gap in Cohn, *Localization in semifirs*,
  Bull. London Math. Soc. 6 (1974) 13–20.
- **Counterexample to Theorem 7.11.4 as printed.** R = k⟨x, y⟩, Σ = {xy}. Then u = (xy)⁻¹ makes e = yux an idempotent of R_Σ. It is
  neither 0 nor 1: let x and y act on a space with basis e₀, e₁, … as the left and right shifts, so that xy = 1, u = 1 and e = yx is a
  proper nonzero projection. So R_Σ is not a domain. The book makes this remark itself on p. 500, four pages before
  the theorem. Its proof replaces Σ by the set of all matrices inverted over R_Σ and claims, by Corollary 2.3.2, that this set is
  factor-inverting. Here it is not, since x is not inverted.
- **Counterexample to all three results with Σ factor-inverting** (Bergman). R = k⟨x₁, x₂, y₁, y₂⟩, z = x₁y₁ + x₂y₂, S = R[z⁻¹]. The
  argument below takes k = ℝ. For any field k see Cohn–Dicks, p. 412.
  - *A stably free module.* The row X = (x₁, x₂) maps S² onto S, with right inverse (y₁, y₂)ᵀz⁻¹. So Q = ker X satisfies
    Q ⊕ S ≅ S².
  - *A specialization.* Let A = ℍ[s, t] with s, t central, a = s + i, b = t + j. Then ab − ba = 2k is a unit, so
    a·b(2k)⁻¹ + b·(−a)(2k)⁻¹ = 1. Hence x₁ ↦ a, x₂ ↦ b, y₁ ↦ b(2k)⁻¹, y₂ ↦ −a(2k)⁻¹ defines a homomorphism S → A with z ↦ 1. In
    particular S has UGN.
  - *Q is not free.* If it were, it would have rank 1, and so would Q ⊗_S A = ker((a, b) : A² → A) ≅ aA ∩ bA. So aA ∩ bA = cA for some
    c ≠ 0. This right ideal contains (s² + 1)b = a(s − i)b = b(s² + 1) and (t² + 1)a = b(t − j)a = a(t² + 1), so the leading form of c
    divides both s²t and st². Hence it is a scalar times a divisor of st. Write c = ap = bq. Its leading form is a multiple of s
    and of t, so it is st after scaling c on the right. So p = t + α and q = s + β with α, β ∈ ℍ. Comparing coefficients in
    (s + i)(t + α) = (t + j)(s + β) gives α = j, β = i and iα = jβ, that is k = −k. This is a contradiction.
  - *Conclusion.* S is not an Hermite ring, so it is not a semifir and not a fir, although R is a fir.
  - *The set is factor-inverting.* Let Σ′ be the set of all matrices over R that are invertible over S, so R_Σ′ = S. It is
    multiplicative, and its members are full because S has UGN. If AB ∈ Σ′ with A, B square, then A has a right inverse over
    S, so A is invertible, because S is weakly finite. For weak finiteness use Bergman's presentation of the monoid of
    finitely generated projective S-modules, with generators [S], [Q] and the relation 2[S] = [S] + [Q] (Cohn–Dicks, p. 412).
    Both generators have rank 1, so S^N ≅ S^N ⊕ P forces P = 0. This refutes Theorem 7.11.7.
  - *Lemma 7.11.3 for X = (x₁, x₂) and Σ′.* Suppose XT = (u, v) with T ∈ GL₂(S) and the nonzero entries right independent. The
    entries generate S. If both are nonzero, then S² ≅ S, against IBN. If one is zero, the other is a unit, and Q ≅ S is free,
    a contradiction.
- **Counterexample to Exercise 7.11.12.** With R, S, Q as above, let S′ be the S-ring obtained by adjoining a universal isomorphism
  Q ≅ S. By G. M. Bergman, *Coproducts and some universal ring constructions*, Trans. Amer. Math. Soc. 200 (1974) 33–88,
  Theorem 5.2, every finitely generated projective S′-module is free of unique rank, so S′ is Hermite. Moreover M ⊗_S S′ ≠ 0 for
  every nonzero S-module M. So a square matrix over S that is invertible over S′ is surjective over S, hence invertible
  by weak finiteness. The matrices inverted by R → S′ are therefore those in Σ′, the localization is S, and Σ′ is not
  factor-complete, by Cohn–Dicks, Theorem 1.
- **Repair:** Cohn–Dicks, Theorem 1 (p. 411): for a semifir R and a set Σ of matrices over R, the following are equivalent: Σ is
  factor-complete; every stably free left R_Σ-module is free of unique rank; R_Σ is a semifir. By their §3 (p. 415) the same holds with
  "fir", "left fir" or "right fir" in place of "semifir".
  - Not affected: Theorem 7.11.6 (localization preserves left hereditary rings, for any Σ) and Proposition 7.5.9(ii) (the embedding for
    factor-inverting Σ).
  - Two conclusions drawn from Theorem 7.11.7 remain true: k⟨X⟩_rat is a fir (Cohn–Dicks, Corollary 6 and p. 416), and
    the group algebra of a free group over a field is a fir, Corollary 7.11.8 (Cohn–Dicks, p. 411).
  - Exercise 7.11.12 holds when the homomorphism is onto (compare Exercise 7.11.7): complete the image of A, and lift the
    completion.
- **Lean:** none.
- **Published errata / prior reports:** no erratum known. Cohn–Dicks (1976) give the correct theorem and the counterexample.
  The notes to Chapter 7 name that paper as the source of Theorem 7.11.4. The previous edition, *Free Rings and their
  Relations*, 2nd ed., Academic Press 1985, §7.10, has the lemma and the theorem correctly: Lemma 10.3 assumes that Σ is
  factor-complete, and Theorem 10.4 (p. 457) says that R_Σ is a semifir if and only if Σ is factor-complete. The 2006 edition
  rewrote both the statements and the proofs ("Clearly R_Σ′ = R_Σ so we may assume Σ to be factor-inverting"), so the change is
  not a misprint.

## P. M. Cohn, *The divisor group of a fir*, Publ. Sec. Mat. Univ. Autònoma Barcelona 26 (1982), no. 1, 131–163, Theorem 6.5 (proof on pp. 158–159)

- **Result / Claim:** Theorem 6.5: "Let k⟨X⟩ be the free algebra on an infinite set X, let X′ be a subset of X with an infinite
  complement in X, and denote be Σ = Σ(X′) the set of all full matrices over k⟨X⟩ totally coprime to X′, then the
  localization k⟨X⟩_Σ is a fir." ("Totally coprime to X′": no factor is stably associated to an element of X′.) DaRT
  relevance: `PROP_000093` (fir). Theorem 6.6 of the paper (a simple principal ideal domain) builds on it.
- **Status:** true, proof repaired. The step that shows Σ(X′) to be factor-complete is invalid. The repair below is
  informal, independently checked. Given Theorem 6.5, Theorem 6.6 was also re-proved informally, and it holds.
- **Defect:** let C = AB ∈ Σ(X′) with A of size n × N, and let D be an (N−n) × N matrix of distinct letters of X∖X′ that do not
  occur in A or B. Cohn must show that (A; D), that is A on top of D, has no factor stably associated to x ∈ X′. He supposes that
  (A; D) = PTQ with T = x ∔ I_{N−1}, puts x = 0, and gets D = (0, P̄₂′)Q̄. "But this means that D ∈ ᴺ⁻ⁿRᴺ has inner rank at most
  N−n−1, which is clearly false."
  - The block P̄₂′ has size (N−n) × (N−1). So the factorization bounds the inner rank of D only by min(N−n, N−1) = N−n, which is the
    true value. There is no contradiction.
  - The argument never uses that C is totally coprime to X′, and without this the claim is false. For A = (x, 0),
    B = (1, 0)ᵀ, C = x and D = (d₁, d₂), the matrix (A; D) = diag(x, 1)·[[1, 0], [d₁, d₂]] does have the factor x.
- **Counterexample:** none; the statement is true.
- **Repair:** *Lemma.* Let F₀ be a free algebra over a field k, p an atom of F₀, and C = AB a full matrix over F₀ with no factor
  stably associated to p, where A is n × N, B is N × n and n < N. Let D be an (N−n) × N matrix of new letters and F = F₀ ∗ k⟨D⟩. Then (A; D) is
  full over F and has no factor stably associated to p.
  1. *A localization where p is not a unit.* Let Σ_p be the set of full matrices over F₀ without a factor stably associated to p, and let
     Λ be the localization of F₀ at Σ_p. Σ_p is multiplicative and closed under square factors, so Λ embeds in the free field U
     of F₀ (Cohn 2006, Proposition 7.5.9(ii)). The number of factors stably associated to p extends to an additive
     ℤ-valued function on U∖{0} (Cohn 2006, Theorem 7.10.2). It is ≥ 0 on Λ∖{0} and equals 1 at p. So p is not a unit of the
     domain Λ, and Λ/Λp ≠ 0.
  2. *Making the complement free.* C is invertible over Λ. So the rows of A span a free direct summand of rank n of the left module Λᴺ,
     with a finitely generated projective complement P, and U ⊗ P has rank N−n. Let Λ′ be the Λ-ring obtained by adjoining a universal
     isomorphism P ≅ Λᴺ⁻ⁿ. By Bergman, *Modules over coproducts of rings* and *Coproducts and some universal ring constructions*,
     Trans. Amer. Math. Soc. 200 (1974) 1–32 and 33–88 (Theorem 5.2 and its proof), every Λ-module M embeds in Λ′ ⊗ M, and every
     finitely generated projective Λ′-module is Λ′ ⊗ M with M finitely generated projective over Λ.
  3. *Λ′ is weakly finite and has UGN.* An isomorphism U ⊗ P ≅ Uᴺ⁻ⁿ gives a homomorphism Λ′ → U, so Λ′ has UGN. If
     Λ′ʳ ≅ Λ′ʳ ⊕ (Λ′ ⊗ M) with M projective over Λ, then U ⊗ M = 0 by ranks. As M embeds in some Λˢ ⊆ Uˢ, M = 0.
  4. *Evaluation.* Let D₀ be the matrix over Λ′ whose rows are a basis of the free complement Λ′ ⊗ P. Then (A; D₀) is invertible over
     Λ′. Let ρ: F → Λ′ extend F₀ → Λ′ with ρ(D) = D₀. If (A; D) were not full, then (A; D₀) would contradict UGN. If (A; D) had a factor E
     stably associated to p, then ρ(E) would be invertible by weak finiteness, and so p would be a unit of Λ′. Then
     Λ′ ⊗ (Λ/Λp) = 0, so Λ/Λp = 0 by step 2. This contradicts step 1. ∎

  *Theorem 6.5.* Let AB ∈ Σ(X′) with A, B rectangular. As X∖X′ is infinite, take the entries of D among its letters that do not occur
  in A or B. The lemma, applied to each p ∈ X′, gives (A; D) ∈ Σ(X′). So Σ(X′) is factor-complete, and k⟨X⟩_Σ(X′) is a fir by Cohn–Dicks 1976,
  Theorem 1 and §3 (see the previous entry).
- **Lean:** none.
- **Published errata / prior reports:** none known. Cohn, *The Rational Hull of a Semifir*, J. London Math. Soc. (2) 35 (1987) 263–275,
  Lemma 5.1, proves a similar statement with a different argument, which does use the hypothesis on C. That proof was
  not checked.

### Downstream citations

- P. M. Cohn, A. H. Schofield, *Two examples of principal ideal domains* (1985), quotes Theorem 6.6. That paper has defects of its own; see
  its entry above.
