module

public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.Distributive.DistributiveHelpers


@[expose] public section

universe u

namespace DartLean

/-! # `T_100713` — semiperfect ∧ left distributive ⟹ left serial

**Citation** (`T_100713/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), 6.39(2) (a semiperfect right distributive ring is a finite direct product of right
uniserial rings), mirrored to the left.

**Proof** (left modules throughout; `P_104` is distributivity of the lattice of left ideals).
1. *Idempotents are central* (`DartLean.idem_mul_mul_one_sub_eq_zero_of_distrib`).  For `e² = e` and `b = e r (1 - e)`,
   `e = (e + b) - b ∈ Re ∩ (R(e + b) + R(1 - e))`, and `Re ∩ R(1 - e) = 0`, so distributivity
   puts `e` in `R(e + b)`: `e = s(e + b)`.  Multiplying by `e` on the right gives `e = s e`, so
   `s b = 0` and `b = e b = s e b = 0`.  Thus `e R (1 - e) = 0 = (1 - e) R e`.
2. *Each `R eᵢ` is uniserial* (`chain_of_isLocalIdempotent`).  Semiperfectness gives a complete
   orthogonal family of local idempotents `eᵢ` (`exists_completeOrthogonalIdempotents_of_P_25`);
   they are central by 1.  For `a, b ∈ R e` (`e` central local), distributivity applied to
   `Ra ∩ (R(a - b) + Rb)` writes `a = r(a - b) + y` with `r(a - b) ∈ Ra`, `y ∈ Rb`, so
   `r b ∈ Ra` and `(1 - r) a ∈ Rb` (Stephenson's criterion, Tuganbaev 1.17).  In the local corner
   `eRe` one of `e r e`, `e(1 - r)e` is invertible, whence `b ∈ Ra` or `a ∈ Rb`.  Principal left
   ideals inside `Re` are therefore a chain, and so are all left ideals inside `Re`.
3. `R = ⊕ R eᵢ` is a serial decomposition (`P_77_left_of_completeOrthogonalIdempotents`).

**Statement vs. entry.**  Same as the entry.  The mirror (`0:25 ∧ 3:104 ⟹ 3:77`, Tuganbaev's
literal right-handed 6.39(2)) is `T_100713_right`, hence `symmetric: false`. -/

variable {R : Type u} [Ring R]

namespace DistributiveSerial

/-- **Stephenson's criterion** (Tuganbaev 1.17), one instance: in a left distributive ring, for
any `a, b` there is `r` with `r b ∈ Ra` and `(1 - r) a ∈ Rb`. -/
theorem exists_stephenson (h104 : P_104.left R) (a b : R) :
    ∃ r : R, r * b ∈ (Ideal.span {a} : Ideal R) ∧ (1 - r) * a ∈ (Ideal.span {b} : Ideal R) := by
  have hmem : a ∈ (Ideal.span {a} : Ideal R) ⊓ (Ideal.span {a - b} ⊔ Ideal.span {b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have h := Submodule.add_mem_sup (Ideal.mem_span_singleton_self (a - b))
      (Ideal.mem_span_singleton_self b)
    rwa [sub_add_cancel] at h
  rw [h104] at hmem
  obtain ⟨x, ⟨hxa, hxab⟩, y, ⟨-, hyb⟩, hxy⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxab
  refine ⟨r, ?_, ?_⟩
  · have : r * b = r * a - r * (a - b) := by noncomm_ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)) hxa
  · have : (1 - r) * a = y - r * b := calc
      (1 - r) * a = a - r * a := by noncomm_ring
      _ = (r * (a - b) + y) - r * a := by rw [hxy]
      _ = y - r * b := by noncomm_ring
    rw [this]
    exact sub_mem hyb (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))

/-- If `e` is a central idempotent, `b ∈ R e`, and `c (e r e) = e`, then `b ∈ R (r b)`. -/
theorem mem_span_of_corner_inv {e r b c : R} (hcen : ∀ x : R, e * x = x * e)
    (hbe : b * e = b) (hc : c * (e * r * e) = e) : b ∈ (Ideal.span {r * b} : Ideal R) := by
  refine Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩
  have heb : e * b = b := by rw [hcen, hbe]
  have h1 : e * (r * b) = r * b := by rw [hcen, mul_assoc, hbe]
  calc c * (r * b) = c * (e * (r * b)) := by rw [h1]
    _ = c * (e * r * e) * b := by simp only [mul_assoc, heb]
    _ = b := by rw [hc, heb]

/-- In a left distributive ring, the left ideals inside `R e` (`e` a local idempotent) form a
chain. -/
theorem chain_of_isLocalIdempotent (h104 : P_104.left R) {e : R} (hloc : IsLocalIdempotent e)
    (N N' : Ideal R) (hN : N ≤ Ideal.span {e}) (hN' : N' ≤ Ideal.span {e}) :
    N ≤ N' ∨ N' ≤ N := by
  have he := hloc.isIdempotentElem
  have hcen : ∀ x : R, e * x = x * e := DartLean.DistributiveHelpers.idem_comm h104 he
  -- principal left ideals inside `R e` are comparable
  have key : ∀ a b : R, a * e = a → b * e = b →
      b ∈ (Ideal.span {a} : Ideal R) ∨ a ∈ (Ideal.span {b} : Ideal R) := by
    intro a b hae hbe
    obtain ⟨r, hrb, hra⟩ := exists_stephenson h104 a b
    have hspan : ∀ {x y : R}, x ∈ (Ideal.span {y} : Ideal R) →
        Ideal.span {x} ≤ (Ideal.span {y} : Ideal R) := fun hx =>
      (Ideal.span_singleton_le_iff_mem _).mpr hx
    have hc1 : e * (e * r * e) = e * r * e := by rw [← mul_assoc, ← mul_assoc, he.eq]
    have hc2 : e * r * e * e = e * r * e := by rw [mul_assoc, he.eq]
    rcases hloc.mem_jacobson_or_isUnit (e * r * e) hc1 hc2 with hJ | ⟨c, -, -, -, hc⟩
    · obtain ⟨c, -, -, -, hc⟩ := exists_corner_inv_sub_of_mem_jacobson he hc1 hc2 hJ
      right
      have hsub : e - e * r * e = e * (1 - r) * e := by
        rw [mul_sub, mul_one, sub_mul, he.eq]
      rw [hsub] at hc
      exact hspan hra (mem_span_of_corner_inv hcen hae hc)
    · left
      exact hspan hrb (mem_span_of_corner_inv hcen hbe hc)
  by_contra hcon
  rw [not_or, IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hcon
  obtain ⟨⟨x, hxN, hxN'⟩, ⟨y, hyN', hyN⟩⟩ := hcon
  have hxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN hxN)
  have hye := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN' hyN')
  rcases key x y hxe hye with h | h
  · exact hyN ((Ideal.span_singleton_le_iff_mem _).mpr hxN h)
  · exact hxN' ((Ideal.span_singleton_le_iff_mem _).mpr hyN' h)

end DistributiveSerial

open DistributiveSerial DuoPInjective PIRSerial in
/-- **T_100713** (matching `T_100713/LOG.yaml`, side codes `0:25 ∧ 2:104 ⟹ 2:77`):
*semiperfect ∧ left distributive ⟹ left serial.* -/
@[dart_ring_theorem]
theorem T_100713 : P_25 R ∧ P_104.left R → P_77.left R := by
  rintro ⟨h25, h104⟩
  obtain ⟨n, ε, hε, hloc⟩ := exists_completeOrthogonalIdempotents_of_P_25 h25
  exact P_77_left_of_completeOrthogonalIdempotents hε fun i N N' hN hN' =>
    chain_of_isLocalIdempotent h104 (hloc i) N N' hN hN'

/-- **T_100713, mirror** (`0:25 ∧ 3:104 ⟹ 3:77`; Tuganbaev 6.39(2) as stated). -/
theorem T_100713_right : P_25 R ∧ P_104.right R → P_77.right R := fun ⟨h25, h104⟩ =>
  T_100713 (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, h104⟩

end DartLean
