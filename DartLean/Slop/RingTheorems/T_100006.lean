module

public import DartLean.Slop.RingTheorems.T_413

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is commutative AND ring is nil radical `===>` ring is rad-nil."*

**Why it is worth adding.** `PROP_000022` ("nil radical") is the single inclusion `J(R) ⊆ Nil(R)`;
`PROP_000128` ("rad-nil") is the set *equality* `J(R) = Nil(R)`, and is flagged
`commutative_only` in DaRT. In a commutative ring the reverse inclusion `Nil(R) ⊆ J(R)` is free
(a nilpotent `x` makes `1 - xy` a unit for every `y`), so on the whole domain where `PROP_000128`
may be asked the two properties are *the same property*. DaRT records only the
forward projection `LOG_000413`. The rule is new, and over the stored 216-ring table the rule fills the `PROP_000128` cell of two rings that currently
have none — `RING_000043` and `RING_000063`.

**Proof.** `T_413_converse` (`DartLean/Slop/RingTheorems/T_413.lean`), of which this is a verbatim
restatement under the synthetic rule number; the equivalence `T_413_iff` is proved there too.

**Citation.** `Nil(R) ⊆ J(R)` is a real (if short) lemma, not a definitional identity, and is
cited accordingly: [LamFC] Lemma (4.11), p 53 (T. Y. Lam, *A First Course in Noncommutative Rings, 2nd ed.*, GTM 131 (2001)) — *"If a left (resp. right)
ideal 𝔞 ⊆ R is nil, then 𝔞 ⊆ rad R"* — proved exactly by the quasi-regularity argument this
docstring already gives (`1 - xy` invertible for nilpotent `xy`). DaRT's `PROP_000022`
restricts to commutative `R`, where `Nil(R)` is an ideal, so Lam's noncommutative statement
applies directly and is not weakened. See `CITE.yaml` (`PUB_000002`, DaRT's own upstream record
for this book).

**Strengthening.** Together with `LOG_000413` this *is* an equivalence on commutative rings, so
DaRT could record the same content more tidily by promoting `LOG_000413` itself to `variety: 1`
(its hypotheses already contain `PROP_000001`) instead of adding a second row — exactly the
alternative noted for `T_100009`. It is recorded here as a `variety: 0` forward rule
because that is the single direction DaRT is actually missing.

**Both hypotheses are needed.** `PROP_000001` is not droppable: `PROP_000128` bundles
commutativity into its own statement (DaRT's `commutative_only` flag), and the inclusion
`Nil(R) ⊆ J(R)` genuinely uses it — in a noncommutative ring the *set* of nilpotents is not an
ideal and need not lie in `J(R)` (in `M₂(k)`, `J = 0` while `e₁₂ ≠ 0` is nilpotent).
`PROP_000022` is not droppable either: `ℤ_(p)` is commutative with `J = pℤ_(p) ≠ 0 = Nil`, so it
is not rad-nil. -/
@[dart_ring_theorem]
theorem T_100006 : P_1 R ∧ P_22 R → P_128 R := T_413_converse

end DartLean
