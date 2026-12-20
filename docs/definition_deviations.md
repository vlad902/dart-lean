# Where `dart-lean` diverges from DaRT's literal text

> [!WARNING]
> AI-generated text.

Every place the Lean formalization does **not** say exactly what DaRT's `description` (or expanded
details page) says, so a later reviewer can find them all in one pass.

The standing rule is: formalize DaRT's text; where it is *incomplete*, read its citation;
where it is *wrong* but the intended ring is **obvious**, formalize the intended ring and
record the divergence here; where the intent is genuinely unclear, formalize literally and
let there be a divergence between our formalization and DaRT.

## The obviousness test

A description error counts as **obvious** only when something independent arbitrates:

1. a **citation** that pins the ring, or
2. the description is **self-contradictory / does not parse**, or
3. **DaRT's own recorded cells** (or the entry's own name) are refuted by the literal reading.

Two or three of these agreeing is the usual case.  When *none* of them fires — no citation, an
internally consistent description, and only one cell in tension — the intent is not obvious and the
literal reading stands.

## Divergences

### Obvious slips

A typo, a missing bound or a wrong word. Anyone reading the entry can see the fix, so these go upstream as plain corrections.

| ring | ref | Summary | DaRT says | Intended reading, and the authority for it |
|---|---|---|---|---|
| `R_115` | — | `E` made concrete from the paper; `K[[X;α]]` | `S = K[X;α]` called the twisted power series ring; `E` given only as "`S`'s minimal left cogenerator"; description ends `"( to be completed)"` | `E` = the concrete `[X⁻¹]K` of [DM86] = F. Dischinger and W. Müller, *Left PF is not right PF*, Comm. Algebra **14** (1986) 1223–1227, **(4)/(5), p. 1225**. Two modelling notes: the cogenerator *property* ((7)–(8)) is Phase 2 and **not** proved, so the Lean ring is literally `TrivSqZeroExt S ([X⁻¹]K)`; and the complement `U` is chosen as the paper chooses it ("we choose an `α(K)`-subspace `U`"), in the equivalent form of a linear projection `π`, by `Classical.choice`. The paper's ring, and ours, is the power series ring `K[[X;α]]`, not `K[X;α]`. The difference matters: `E_S` fails to be injective because it is countably but not finitely generated over the power series ring |
| `R_99` | — | countability is part of the definition | ends "The construction can be made countable."; the ring is otherwise any valuation domain Krull's theorem gives for `ℤⁿ` (lex) | `K` countable (`R_99.Param`). DaRT's own `DIM_000003 = ℵ₀` (input) is false for the uncountable realizations (e.g. the Hahn-series valuation ring, of cardinality `𝔠`), and the sentence shows the countable choice is intended |

### Pinned by the citation

Not a typo: the description is incomplete or garbled, but the cited source settles which ring is meant. These are description fixes to report, not questions.

| ring | ref | Summary | DaRT says | Intended reading, and the authority for it |
|---|---|---|---|---|
| `R_31` | H23 | the ring is `KS/cKS` | details page ends `R = K[S]`, and indexes the Fourier series `i = 1…n` | `R = KS/cKS`, series indexed `k = 0…n`. Chatters–Hajarnavis, *Rings with Chain Conditions* Ex. 1.36, pp. 27–30 — exactly DaRT's own `CITE_000087` page range. The quotient is what creates the zero products. The `k = 0` term puts the constant series `g ≡ 1` in `F`, so the central element `c = id + 1` is one of the generators of `G` (`AnalyticTrans.c_mem_bergmanGen`, hence `c_mem_bergmanG`); the construction of `S` and `cKS` needs `c ∈ G`, and whether `c ∈ G` under DaRT's `i = 1…n` indexing is not established |
| `R_81`/`R_82` | H56 | `ψ` is defined on `R₂` | details page: `ψ : R → End(K_F)`; "image of `ψ` restricted to `R` is `R₇₀`" | `ψ` is defined on **`R₂`** (else `Q = R + J` collapses to `R`, contradicting the page's next sentence); the `R₇₀` claim is about Goodearl's *other* map `θ`. Goodearl, *VNR*, Example 5.12 |
| `R_56` | H85 | the module actions are missing | "the trivial extension `T(S,D)` of `S` by the `S`-module `D`", with no action given; "existentially closed" undefined | `R_56.Param` adds the two pieces of data that [FM92] = C. Faith and P. Menal, *A counter example to a conjecture of Johns*, Proc. Amer. Math. Soc. **116** (1992) 21–26, **Cor. 2.3, pp. 23–24** (= Cohn, *Skew Fields*, p. 392 (9)–(10)) uses: a transcendental `a ∈ D` and an `F`-algebra embedding `α : D → C_D(a)` (which exists for e.c. `D`: Cohn, *Skew Fields*, Cor. 6.5.10, p. 315). The right action is `w·(d'⊗p) = p(a)·w·d'`, and the left action is left multiplication by `(α⊗β)(s)`, with `β(x) = a`. The cells do not depend on the choice. "Existentially closed" is Cohn p. 309 with Prop. 6.5.1 (finite systems of equations, `F` central; `DartLean/Slop/Rings/R_56/ExistentiallyClosed.lean`). N&Y p. 212's "every *set*" must mean finite sets, since no division ring satisfies the literal reading |
| `R_171` | — | the relations are the *defining* relations | "there exists a f.g. projective `M` and a module `N` such that `[M]+[N]=[R]=[R]+[R]`" — i.e. the relations merely *hold* | those are the **defining** relations of the monoid of f.g. projectives (T. Y. Lam, *Exercises in Modules and Rings*, Springer (2007), Ex. 18.11, pp. 362–363). The literal reading is vacuous: `M = R`, `N = 0` satisfies it in *any* ring with `R ≅ R²`. Formalized through Bergman's presentation ([Berg74] = G. M. Bergman, *Coproducts and some universal ring constructions*, Trans. Amer. Math. Soc. **200** (1974) 33–88, **Thm. 6.2, pp. 49–51**), which realizes the strong reading; the monoid computation itself (Bergman's hard half) is **not** formalized, only the presentation and `R ≅ R²`. Lean takes the *minimal* realization: it omits the universal isomorphism `P ⊕ Q ≅ k¹` that Thm. 6.2's literal recipe also adjoins (`s = 2`), which is redundant and leaves the projective monoid unchanged |
| `R_172` | — | which module `M` is meant | "using `M` from the construction of `S = R_171`" | `M = e·R_171`, `e` Bergman's universal idempotent ([Berg74] Thms. 5.1/6.1). DaRT's `RING_000171` description is `(to be added)` and never says *which* module `M` is, so the identification is supplied by the citations, not by DaRT's text. `R_172.mem_M` and `R_172.isCompl_M_N` (the Peirce splitting `M ⊕ N ≅ R_171`) are in the file so the reading is checkable |
| `R_121` | H44 | description gives the quantum torus; the ring is its skew group ring | `R = k⟨x,x⁻¹,y,y⁻¹⟩/(xy−λyx)` | that is the quantum torus `S`, a **domain**; the ring is the order-2 skew group ring `R = S ∗ {1,h}`, `h` the automorphism `x ↦ x⁻¹`, `y ↦ y⁻¹`. K. R. Goodearl, *Simple Noetherian rings — the Zalesskii–Neroslavskii examples*, Ring Theory (Waterloo 1978), LNM **734**, Springer (1979) 118–130, Example II (with `k = F(z)`, `λ = z`); char 2 exists precisely so `1+h = 1−h` is square-zero. Refutes DaRT's own name ("with zero divisors") and `domain = False` |

### Confirm with the maintainer

Either our formalization replaces the object DaRT describes, or no source settles the reading. Raise these upstream as questions.

| ring | ref | Summary | DaRT says | Intended reading, and the authority for it |
|---|---|---|---|---|
| `R_200` | H20 | Makar-Limanov's skew field, or Kolesnikov's? (non-isomorphic) | description `(to be added)`; two "(whole article)" citations, `CITE_000674` (Makar-Limanov, J. Algebra 93 (1985) 117–135) and `CITE_000675` (Kolesnikov, Algebra and Logic 39 (2000) 378–395), whose universes differ: [Kol00] = P. S. Kolesnikov, *The Makar-Limanov algebraically closed skew field*, Algebra and Logic **39** (2000) 378–395; its §6 (6.1), p. 394, says his `A` (support in some `G^{(n)}`, unbounded exponent denominators) properly contains Makar-Limanov's `⋃_{m,n} A_{m,n}` | `Def.lean` takes **Makar-Limanov's** `⋃_{m,n} A_{m,n}` (§1, pp. 117–119: group, order, derivations (1)–(2), product (3) all checked against both papers), with an arbitrary alg. closed char-0 field `K` as `R_200.Param`. Both rings satisfy both recorded cells; only the choice between them is unconfirmed |

### Modelling choices (not errors)

Deliberate choices about how to represent a ring that DaRT describes correctly. Nothing here needs reporting.

| ring | ref | Summary | DaRT says | Intended reading, and the authority for it |
|---|---|---|---|---|
| `R_108` | — | Cozzens' characterization of universal differential fields | "a **universal differential field** `k`" (Kolchin's model-theoretic sense: every f.g. differential extension of a f.g. sub-extension embeds back) | `R_108.Param` formalizes **Cozzens' §1 characterization** instead (two first-order existence conditions on `D`-linear/polynomial equations over `k`) — strictly weaker than Kolchin's definition, so anything proved from it holds of every Kolchin-universal field, but the hypothesis as formalized is not literally Kolchin's. Not a correction of an error, just a deliberate weaker-but-sufficient reading, taken because it's what DaRT's own citation (`CITE_000236`, Cozzens 1970) states and what the ring's own theorems consume |
| `R_161` | — | concrete coordinatizing ring, bridged to von Neumann's geometry | "Let `L` be an irreducible continuous geometry in case ∞ … as constructed in von Neumann's *Examples of Continuous Geometries*. The ring resulting from von Neumann's coordinatization theorem is the required ring." | DaRT defines the ring only up to isomorphism, as the regular ring whose lattice of principal right ideals is `L`. Formalizing the coordinatization theorem itself is out of reach (von Neumann, *Continuous Geometry*, Part II, Thm 14.1, p. 208). So `R_161 prm` is the **concrete coordinatizing ring**, the rank-metric completion of `lim→ M_{n_v}(D)` along block-diagonal embeddings (von Neumann, *Continuous Geometry*, Thm 18.1, p. 237, via K. R. Goodearl, *Simple self-injective rings need not be artinian*, Comm. Algebra **2** (1974) 83–89, p. 86), presented as the opposite ring so that principal right ideals match von Neumann's *left* subspaces (§2, p. 101). Von Neumann's `L^(∞)[D]` is formalized **literally** and separately as `vNGeometry` (§§2–7), and the link is the bridge theorem `R_161.BridgeStatement`: principal right ideals of `R_161 prm` ≃o `L^(∞)[D]`. Only the uniqueness half of coordinatization is cited. `Param` is von Neumann's own freedom: any division ring `D` and any `k_i ≥ 2` (§5) |
| `R_128` | — | one member of Reid's family: `a_r = 1`, `t = 2`, `C` built over `ℤ` | "Let `A = R_69` (`ℤ_(2)`) … The ring in question is a localization of a ring between `A` and `Â`. (See link for details, `C_M` in the article.)" — Reid's `C_M`, which depends on units `a_r ∈ A`, exponents `n_r` and a local parameter `t` | M. Reid, *Akizuki's counterexample*, arXiv:alg-geom/9503017 (1995): `z = a₀ + a₁tⁿ¹ + ⋯`, `C = A[t(z₀ − a₀), (zᵢ − aᵢ)²]`, `M = (t, t(z₀ − a₀))`. `R_128.Param` keeps `n_r` (with `z₀` transcendental) free but fixes `a ≡ 1` and `t = 2`, so cells are proved only for that subfamily. The pin is effectively `a_r = 1` for `r ≥ 1`: `a₀` is irrelevant, since `C` depends only on the `zᵢ − aᵢ` and `z₀ − a₀ = ∑_{j≥1} aⱼtⁿʲ` does not involve `a₀`. Once `a_r` is free, `t = 2` is WLOG (`t = 2u` gives the same `C` after `a_r ↦ a_r u^{n_r}`), so the `a_r` pin is the real restriction. `M` is taken as the contraction `C ∩ 2ℤ₂`, which with `a ≡ 1` equals Reid's `(t, t(z₀ − a₀))`, the kernel of reduction to `k`. `C` is built over `ℤ` rather than `ℤ_(2)`; this gives the same `C_M`, since `M ∩ ℤ = (2)` |
| `R_141` | — | coefficient field `k` is a parameter | "the Jaffard–Ohm–Kaplansky construction that yields a Bezout domain with value group `G`" — no field named, no citation | `R_141.Param` = an arbitrary field `k`, ring `(k[G⁺])_T` (P. N. Ánh and M. F. Siddoway, *Gauss' lemma and valuation theory*, Quaest. Math. **39** (2016) 683–692, Thm. 2.5); every previously proved fact holds for all `k` except `#R = #k ⊔ ℵ₀` (so `PROP_000149` holds iff `k` is countable, `R_141_countable_iff`) |
| `R_144` (+`R_145`, `R_147`) | — | Shores–Wiegand's construction, with `x` fixed to the series variable | "`n` pairwise independent maximal valuation rings `D_i`" of `F = ℂ((x^ℚ))`, otherwise unconstrained | `R_144.Param` = any `ℂ`-automorphism `φ` of `F` with `φ(x) = 1 − x`; `R_144 prm = D₁ ∩ φ(D₁)`, `D₁` the canonical valuation ring (Shores–Wiegand, J. Algebra **32** (1974) 152–172, Thm. 4.3 / Ex. 4.4, `n = 2`). SW's further freedom (any nonzero `x` in the maximal ideal of `D₁`, any coefficient field `k`) is fixed to the series variable and `ℂ`. Taken literally, DaRT's family is wider and **not cell-uniform**: `F ≅ ℂ((x^{ℚ×ℚ}))` (Steinitz: both algebraically closed, char 0, cardinality `𝔠`), so `F` has rank-2 maximal valuation rings, and SW's argument with those gives `R = D₁ ∩ D₂` of Krull dimension 2, while Lean proves `DIM_000001 = 1` for the SW family (DaRT records no Krull dimension). The description should say "as in Shores–Wiegand 4.3: `D₂ = φ(D₁)`, value group `ℚ`". `R_145` takes `ℳ = M144 prm`. This loses no member, because `R_144.swapEquiv` (via `φ⁻¹`) carries the other maximal ideal to `M144 prm.symm` |
| `R_138` | — | one member of Nishimura's family: `P = N∖{0}`, `ε_k = ν_k = k`, numbering by choice | "See Example 2.5 of Nishimura … page 64, using the option `F(Z₁,Z₂) = Z₁Z₂`"; Ex. 2.5 fixes `K₀ = ℚ`, `n = 3`, `F`, and leaves to §1 the set `P ⊂ N∖{0}` (1.0.1), the numbering `ρ : ℕ ↠ P` (1.0.2), and strictly increasing `ε_k`, `ν_k ≤ ε_k` ("for example, `ε_k = k`", "`ν_k = k`") | `R_138` takes `P = N∖{0}` (all of it; `S` is countable), the paper's own example `ε_k = ν_k = k`, and some numbering satisfying (1.0.2) (`exists_numbering_138.choose`, used only through its spec). J. Nishimura, *A few examples of local rings, I*, Kyoto J. Math. **52** (2012) 51–87, Thm. 1.4 (p. 59) holds for every admissible `(P, ρ, ε, ν)`, and Ex. 2.5 (p. 64) uses nothing else, so the cells do not depend on the choice |

### Property definitions

| property | Summary | DaRT says | What `dart-lean` formalizes |
|---|---|---|---|
| `PROP_000161` (complete discrete valuation ring) | "discrete" is in the name only | "`R` is a valuation ring and it is complete with respect to the metric furnished by its valuation" | `P_161` in `DartLean/Slop/RingProperties/P_161/Def.lean`: a **discrete** valuation ring (`IsDiscreteValuationRing`) that is `𝔪`-adically complete (`IsAdicComplete (maximalIdeal R) R`). The name and DaRT's own `LOG_000495` (complete DVR ⟹ DVR) fix this reading; the literal one falsifies that rule (the valuation ring of `ℂ_p`: rank one, value group `ℚ`, complete) and DaRT's `PROP_000161 = False` cells on every field (a field is complete for its trivial valuation) |

### Metaproperty definitions

| metaproperty | Summary | DaRT says | What `dart-lean` formalizes |
|---|---|---|---|
| `METAPROP_000016` (equational class) | "equational class" in Higgins–Jackson's sense, not a variety in the ring signature | "The class of rings with the property forms an equational class", linked to Wikipedia's *Variety (universal algebra)* | `MP_16` in `DartLean/RingMetaProperty.lean`: among nontrivial rings, the property is the class of models of a set of **equation systems**, i.e. prenex sentences (any `∀`/`∃` prefix) over a finite conjunction of ring equations (P. M. Higgins and M. Jackson, *Algebras defined by equations*, J. Algebra **555** (2020) 131–156; Thm 3.1: first-order classes closed under `H` and `P`). The linked variety reading forces closure under subrings, which DaRT's own `METAPROP_000003 = false` records refute for 8 of its 10 `true` rows (`ℤ[x] ⊆ ℚ(x)`); the equation-system reading fits all 72 recorded cells, matches DaRT's engine (which derives only `MP16 → MP6`) and its two citations (Tuganbaev 1998, 1.14 and 1.17(3), elementwise `∀∃` criteria). Restricting to nontrivial rings mirrors `MP_11`/`MP_13`/`MP_15` |

### Subset definitions

| subset | Summary | DaRT says | What `dart-lean` formalizes |
|---|---|---|---|
| `SUBSET_000009` (zero divisors) | two-sided reading for noncommutative rings | "(Commutative rings) The subset of elements with nonzero right annihilator (includes zero)." | `DartLean.zeroDivisors R = (nonZeroDivisors R)ᶜ`: elements with a nonzero left **or** right annihilator (Mathlib's `nonZeroDivisors` is two-sided, `notMem_nonZeroDivisors_iff`). It agrees with DaRT's text on commutative rings and on every noncommutative ring DaRT records this subset for (26 domains with `{0}`, the finite `R_25`, and `R_44`). It differs on rings that are not Dedekind finite: if `ab = 1 ≠ ba`, then `b` has zero right annihilator but `(1−ba)b = 0`. So the Lean-only facts for `R_15`, `R_58`, `R_67`, `R_70`, `R_80`, `R_119`, `R_174` (e.g. `R_15`: non-bijective rather than non-injective endomorphisms) hold for the two-sided set only |
