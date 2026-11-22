module

public import DartLean.Slop.Socle.VRing
public import DartLean.Slop.RingProperties.P_75.Def

@[expose] public section

namespace DartLean

universe u

/-! # A commutative V domain is a field

This is DART's own recurring reason for `PROP_000075` failing on integral domains (it is the text
recorded on `RING_000091`, and it is what makes `PROP_000075` fail for `ℤ`, `ℚ[x]`, and every
other non-field domain in the database).

It is a two-line consequence of **Michler–Villamayor Lemma 2.3(a)** (`one_mem_of_leftRegular_of_vRing`,
`DartLean/Slop/Socle/VRing.lean`): over a left V ring a two-sided ideal containing a left-regular element
is the whole ring.  In a commutative domain *every* nonzero element is regular, so every nonzero
principal ideal is `⊤`, i.e. every nonzero element is a unit.

No injectivity, Krull-dimension or Villamayor-criterion machinery is needed. -/

/-- **A commutative V domain is a field.**  Every nonzero `a` is regular, so
`Michler–Villamayor 2.3(a)` makes `(a) = ⊤`, hence `a` a unit. -/
theorem isField_of_P_75_left_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    (hV : P_75.left R) : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, ?_⟩
  intro a ha
  have hone : (1 : R) ∈ Ideal.span {a} :=
    one_mem_of_leftRegular_of_vRing hV
      (I := Ideal.span {a})
      (fun x hx r => Ideal.mul_mem_right r _ hx)
      (Ideal.mem_span_singleton_self a)
      (fun x hx => by
        rcases mul_eq_zero.mp hx with h | h
        · exact h
        · exact absurd h ha)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hone
  exact ⟨b, hb.symm⟩

/-- **A commutative domain that is not a field is not a V ring** — the reusable `PROP_000075`
refuter for the whole "domain" column of DART's ring table. -/
theorem not_P_75_left_of_isDomain_of_not_isField {R : Type u} [CommRing R] [IsDomain R]
    (h : ¬ IsField R) : ¬ P_75.left R :=
  fun hV => h (isField_of_P_75_left_of_isDomain hV)

end DartLean
