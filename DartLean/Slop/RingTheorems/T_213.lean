module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.RingTheorems.T_212


@[expose] public section

universe u

namespace DartLean

namespace T_213Aux

variable {R : Type u} [Ring R]


/-- A semisimple ring is semiprime (`P_11`), in the elementwise form `a * R * a = 0 → a = 0`.

The left ideal `R * a` is a direct summand, say `R = R * a ⊕ J`; write `1 = e + f` accordingly.
Then `e = c * a`, so `a * e = a * c * a = 0`, whence `a = a * e + a * f = a * f ∈ J`. But also
`a ∈ R * a`, so `a ∈ (R * a) ⊓ J = ⊥`. -/
theorem semiprime_of_isSemisimpleRing [IsSemisimpleRing R] (a : R)
    (ha : ∀ r : R, a * r * a = 0) : a = 0 := by
  obtain ⟨J, hJ⟩ := exists_isCompl (Submodule.span R {a})
  have h1 : (1 : R) ∈ Submodule.span R {a} ⊔ J := hJ.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
  have hae : a * e = 0 := by
    rw [← hc]; simpa [← mul_assoc] using ha c
  have haf : a = a * f := by
    calc a = a * (e + f) := by rw [hef, mul_one]
      _ = a * e + a * f := by rw [mul_add]
      _ = a * f := by rw [hae, zero_add]
  have hmem : a ∈ Submodule.span R {a} ⊓ J :=
    ⟨Submodule.mem_span_singleton_self a, haf ▸ J.smul_mem a hf⟩
  rw [hJ.inf_eq_bot] at hmem
  simpa using hmem

end T_213Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000213`: *semisimple* (`P_5`) `<==>` *finitely cogenerated* (`P_103`) **and**
*semiprime* (`P_11`).

Per this repo's left-handed convention `P_103.left` is finite cogeneration of `R` as a *left*
module over itself (DART says "on the right"); `P_5` and `P_11` are symmetric.

**Proof of `⟸`.** `T_212` turns finite cogeneration into "the socle is essential and finitely
generated". In a *semiprime* ring every minimal left ideal is `R ∙ e` for an idempotent `e`
(Brauer's lemma), and the sum of two idempotent-generated left ideals is again one (the explicit
witness `d + g - d * g` in `exists_isIdempotentElem_sup`), so a finitely generated socle is
`R ∙ e` for a single idempotent `e` (`exists_isIdempotentElem_socle`). Then `R ∙ (1 - e)` meets
`soc(R) = R ∙ e` in `0`, so essentiality of the socle forces `e = 1`, i.e. `soc(R) = ⊤`, which is
semisimplicity. That whole chain is packaged as
`isSemisimpleRing_of_semiprime_of_socle` in `DartLean/Slop/Socle/Brauer.lean`.

Semiprimeness is genuinely needed: `ZMod 4` is Artinian local, hence finitely cogenerated, and
not semisimple. -/
@[dart_ring_theorem]
theorem T_213 : P_5 R ↔ P_103.left R ∧ P_11 R := by
  dsimp [P_5, P_103, P_11]
  constructor
  · intro h
    have : IsSemisimpleRing R := h
    exact ⟨P_103_left_of_isArtinianRing R, T_213Aux.semiprime_of_isSemisimpleRing⟩
  · rintro ⟨hfc, hsp⟩
    obtain ⟨hess, hfg⟩ := T_212.mp hfc
    exact isSemisimpleRing_of_semiprime_of_socle hsp hess hfg

end DartLean
