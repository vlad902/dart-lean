# Lean (auto)formalization of the Database of Ring Theory

This is an AI-generated formalization of the
[Database of Ring Theory](https://github.com/rschwiebert/dart_data) (DaRT).
This formalization comes with a [website](https://vlad902.github.io/dart-lean) showing
the contents of the formalization.

This project formalizes the [ring properties](https://ringtheory.herokuapp.com/properties/),
[metaproperties](https://github.com/rschwiebert/dart_data/tree/master/db/ringapp/metaproperty),
[theorems](https://ringtheory.herokuapp.com/rings/logics),
[rings](https://ringtheory.herokuapp.com/rings/), and [ring relations](https://github.com/rschwiebert/dart_data/blob/master/db/ringapp/relation/data.yaml) recorded in DaRT.
This project also goes further, and fills in most metaproperties and ring
properties/subsets/dimensions that are currently unknown in DaRT.

We do not currently aim to formalize the sibling DoME module database.

## Status

The formalization is essentially complete and covers almost all of the entries in the upstream database.
There are a few remaining divergences between the formalization and DaRT (see the Findings section.)

Since almost all definitions in this repository have been auto-formalized, they should undergo increased scrutiny
to ensure they match their DaRT definitions. The definitions of all metaproperties have been reviewed, but only
a third of the ring properties have been thoroughly human-reviewed and almost no ring definitions have been human-reviewed.

## Findings

The formalization found a number of errors and improvements in the database that you can see [here](https://github.com/rschwiebert/dart_data/issues?q=is%3Aissue+author%3Avlad902). This includes a number of previously-unknown errors in the literature.

There is an (LLM-generated) [document](docs/definition_deviations.md) tracking differences in the formalization from the
strict wording of the definitions in the upstream database.
There is also an (LLM-generated) [errata](docs/errata.md) list tracking errors in the literature encountered
during the formalization.

Note that due to [this issue](https://github.com/rschwiebert/dart_data/issues/196), one property is not currently
formalized.

## Conventions

- DaRT prefers to state ring properties/theorems on the right. Following the mathlib convention,
this project states [ring properties](DartLean/RingProperty.lean) on the left and so ring theorems follow as well.
- Most rings in DaRT are concrete specific rings; however, some are families of rings that
are parameterized, e.g. by a [number](https://ringtheory.herokuapp.com/rings/ring/8/) or a
[choice of field/automorphism](https://ringtheory.herokuapp.com/rings/ring/45/). Parameterized
rings explicitly carry around their parameters in an `R_<n>.Param` structure
([example](DartLean/Slop/Rings/R_8/Def.lean)) and it must be shown that a witness of such a
ring actually exists.
- Rings in DaRT are considered to be nontrivial ($`0 \ne 1`$). We state ring theorems for
arbitrary rings, except when it does not hold for the trivial ring--in that case we allow
an additional `Nontrivial R` assumption.
- AI autoformalizations primarily live under `DartLean/Slop/`. The top-level `DartLean/` directory
is exclusively for statements written or audited by a human and `DartLean/Slop` is for the rest. In
contrast, `scripts/` is entirely AI-written.
- This formalization adds some theorems, rings, ring relations, and metaproperties not in DaRT as
part of completing the metaproperties table and proving some errata. These are all numbered 100,000+n,
e.g. [`T_100002`](DartLean/Slop/RingTheorems/T_100002.lean).
- `dart-lean` uses mathlib definitions of rings/ring properties or otherwise defines them itself, even
when a corresponding TauCeti definition exists. This is to avoid the TauCeti definition potentially
being changed underneath us, instead we use equivalence theorems to the TauCeti definitions to make
use of them.

## Verification

This formalization follows a similar approach to one used by the
[Equational Theories Project](https://github.com/teorth/equational_theories).

The formalization tags formalized entries from the database with specific attributes, for example the following
statement tagged with the `dart_metaproperty` attribute proves that property 1 (commutativity) has metaproperty 3 (passes to subrings.)
```lean
@[dart_metaproperty]
theorem MP_3_P_1 : MP_3 P_1 := by
  ...
```

The attributes check that every tagged theorem/definition matches the expected shape of the given statement and
has no `sorry` in its own file; `lake build AxiomCheck` checks that none depends on `sorry` or a custom axiom anywhere. The attributes then register the exported theorem statement in an environment extension that can be exported
using `lake exe export_results`. The following invocation can be used to compare the formalization against the pinned DaRT
submodule:

```sh
lake exe export_results --closure > /tmp/closure.json
python3 scripts/compare_dart.py /tmp/closure.json
```

By default `export_results` only exports the directly proven properties/subsets/dimensions, but most of these fields in DaRT
are actually derived by applying "logic rules" (ring theorems). `lake exe export_results --closure` will compute this closure
and print out the result. The closure's soundness theorem is kernel-checked, but running the
algorithm requires trusting the Lean compiler. `scripts/compare_dart.py` then consumes that JSON file and compares it DaRT to
reports errors and less serious improvements/inconsistencies. Because subsets/dimensions in DaRT are free text
it cannot compare everything, but the script normalizes the most common values (numbers, $\infty$, $\{0\}$, $R$, etc.)
and compares those. The remaining (~120) values have only had an LLM review them for fidelity against DaRT's stated values.

Note that the entire verification pipeline is written by an LLM.
While pieces of it have been human-inspected, it has not withstood serious human review so this is a weakness.

A comparator challenge/solution file is not included. It would be possible to have a script generate
entries for every ring property/metaproperty/etc. included in DaRT in a massive `Challenge.lean`, but this
file would be completely unreadable and you would still be left to check hundreds of definitions to verify
the final output. I've decided against doing this for now but am open to feedback.

## Dependencies

The formalization makes use of Mathlib, TauCeti, many of Nailin Guan's
[commutative algebra PRs](https://leanprover-community.github.io/queueboard/on_the_queue.html?search=Thmoas-Guan&length=100)
to mathlib (in `MathlibPRs/`), and the formalization of the
[counterexample to the Köthe conjecture](https://github.com/tadamcz/koethe).

## Build

```sh
git submodule update --init
lake exe cache get
lake build
```

To check that no tagged declaration depends on `sorry` or a new axiom:
```sh
lake build AxiomCheck
```

If you want to be extra paranoid and have lots of RAM, run:
```sh
# Avoid writing a >7GB lean4export dump to tmpfs that will cause swapping
mkdir -p ~/.cache/lake-check
TMPDIR=~/.cache/lake-check lake check --paranoid
```
