module

public import DartLean.RingProperties.P_80.Def
public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_100269

@[expose] public section

universe u

namespace DartLean

/-! # `T_100704` — Boolean ∧ Baer ⟹ self-injective

**Source.**  B. Brainerd and J. Lambek, *On the ring of quotients of a Boolean ring*, Canad.
Math. Bull. **2** (1959) 25–29, Corollary 4: a complete Boolean ring is self-injective.  A
Boolean ring `B` is Baer iff it is complete as a Boolean algebra (`r(X) = eB` makes `1 - e` the
supremum of `X`), so the rule is Corollary 4.

**Proof (formalized, direct).**  Let `B` be Boolean (hence commutative) and Baer, `I` an ideal
and `g : I → B` linear.  For `e, e' ∈ I`: `g e = e · g e` (as `e = e²`) and
`e · g e' = g (e e') = e' · g e`.  Baer gives `l(T) = B t`, `t² = t`, for `T = g(I)`.  Then
`g e · t = 0`, and `e - g e ∈ l(T)` because `(e - g e) · g e' = e' · g e - g e · g e' = 0`
(`g e · g e' = g e · e · g e' = g e · e' · g e = e' · g e`).  So `(e - g e) t = e - g e`, i.e.
`e t = e - g e`, i.e. `e (1 - t) = g e`: `g` is multiplication by `1 - t`, and Baer's criterion
makes `B` self-injective.  This avoids the supremum and infinite-distributivity steps.

The rule needs Boolean, not merely commutative von Neumann regular (DaRT's R_100737,
`LC(βℕ, F̄_p)`, is commutative regular Baer and not self-injective).  Since a Boolean ring is
commutative, the mirror `T_100704_right` also holds.
-/

namespace BooleanBaerInjective

variable {R : Type u} [Ring R]

/-- **Brainerd–Lambek 1959, Cor. 4 (Baer form).** A Boolean Baer ring is self-injective. -/
theorem injective (hB : P_152 R) (h7 : P_7 R) : Module.Injective R R := by
  have hc := DartLean.boolean_mul_comm hB
  refine Module.Baer.injective fun I g => ?_
  set T : Set R := Set.range fun x : I => g x with hT
  obtain ⟨t, ht, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h7 T)
  refine ⟨LinearMap.toSpanSingleton R R (1 - t), fun e he => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hfe : ∀ (x : R) (hx : x ∈ I), g ⟨x, hx⟩ = x * g ⟨x, hx⟩ := by
    intro x hx
    have : (⟨x, hx⟩ : I) = x • (⟨x, hx⟩ : I) := Subtype.ext (hB x).eq.symm
    conv_lhs => rw [this, map_smul]
    rfl
  have hcross : ∀ (x : R) (hx : x ∈ I) (y : R) (hy : y ∈ I),
      x * g ⟨y, hy⟩ = y * g ⟨x, hx⟩ := by
    intro x hx y hy
    have h1 : (x • (⟨y, hy⟩ : I)) = y • (⟨x, hx⟩ : I) :=
      Subtype.ext (by change x * y = y * x; exact hc x y)
    have := congrArg g h1
    rwa [map_smul, map_smul] at this
  have htmem : t ∈ leftAnnihilator T := hL ▸ Ideal.mem_span_singleton_self t
  have hgt : g ⟨e, he⟩ * t = 0 := by
    rw [hc]; exact htmem _ ⟨⟨e, he⟩, rfl⟩
  have hmem : e - g ⟨e, he⟩ ∈ leftAnnihilator T := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    have h1 : g ⟨e, he⟩ * g ⟨y, hy⟩ = y * g ⟨e, he⟩ := by
      calc g ⟨e, he⟩ * g ⟨y, hy⟩ = g ⟨e, he⟩ * (e * g ⟨y, hy⟩) := by
            conv_lhs => rw [hfe e he]
            rw [hc e, mul_assoc]
        _ = g ⟨e, he⟩ * (y * g ⟨e, he⟩) := by rw [hcross e he y hy]
        _ = y * g ⟨e, he⟩ := by
            rw [← mul_assoc, hc _ y, mul_assoc, (hB _).eq]
    rw [sub_mul, hcross e he y hy, h1, sub_self]
  rw [hL] at hmem
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp hmem
  have h2 : (e - g ⟨e, he⟩) * t = e - g ⟨e, he⟩ := by
    rw [← hc', mul_assoc, ht.eq]
  rw [sub_mul, hgt, sub_zero] at h2
  rw [mul_sub, mul_one, h2, sub_sub_cancel]

end BooleanBaerInjective

variable {R : Type u} [Ring R]

/-- **T_100704** (matching `T_100704/LOG.yaml`, side codes `0:152 ∧ 0:7 ⟹ 2:80`):
*Boolean ∧ Baer ⟹ left self-injective.* -/
@[dart_ring_theorem]
theorem T_100704 : P_152 R ∧ P_7 R → P_80.left R := fun ⟨hB, h7⟩ =>
  BooleanBaerInjective.injective hB h7

/-- **T_100704, mirror** (`0:152 ∧ 0:7 ⟹ 3:80`). -/
theorem T_100704_right : P_152 R ∧ P_7 R → P_80.right R := fun ⟨hB, h7⟩ =>
  BooleanBaerInjective.injective (P_152.symmetric hB) (P_7.symmetric h7)

end DartLean
