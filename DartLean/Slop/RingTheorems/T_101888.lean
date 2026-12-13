module

public import DartLean.Slop.Injectivity.ReversibleMininjective
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

open RevMin

variable {R : Type u} [Ring R]

/-! # `T_101888`: a reversible left CS ring is right mininjective

*"ring is reversible AND ring is CS on the left ===> ring is mininjective on the right"*
(`T_101888/LOG.yaml`, side codes `0:35 ∧ 2:110 ⟹ 3:179`).

**Proof.**  If `R` is not right mininjective, `exists_setup` gives `k, y` with `Rk ∩ Ry = 0` and
`l(k) ⊆ l(y)`.  By left CS, `Ry` is essential in a summand `D` of `R`, with complement `D'`; write
`1 = e + e'`, `e ∈ D`, `e' ∈ D'`.  Then `x e = x` for `x ∈ D`, `e² = e`, and `e` is
central since a reversible ring is semicommutative (`e (1 - e) = 0` gives `e r (1 - e) = 0`, and
`(1 - e) e = 0` gives `(1 - e) r e = 0`).  So `e y = y e = y`.  The left ideal `Rk ∩ D` is
contained in `D` and meets `Ry` trivially, so by essentiality it is zero; but `e k = k e` lies in
it, so `e k = 0`, hence `e y = 0` (as `l(k) ⊆ l(y)`), i.e. `y = 0`, contradiction. -/

@[dart_ring_theorem]
theorem T_101888 : P_35 R ∧ P_110.left R → P_179.right R := by
  rintro ⟨h35, h110⟩
  by_contra hn
  obtain ⟨k, y, h⟩ := exists_setup h35 hn
  have hcs : ∀ I : Ideal R, I ≠ ⊥ →
      ∃ D : Ideal R, (∃ D' : Ideal R, IsCompl D D') ∧ IsEssentialIn I D := h110
  have hy0 : Ideal.span ({y} : Set R) ≠ ⊥ := fun hb =>
    y_ne h (Ideal.span_singleton_eq_bot.mp hb)
  obtain ⟨D, ⟨D', hc⟩, hID, hess⟩ := hcs _ hy0
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ D ⊔ D' from hc.sup_eq_top ▸ Submodule.mem_top)
  have hxe : ∀ x ∈ D, x * e = x := by
    intro x hx
    have h1 : x - x * e ∈ D := D.sub_mem hx (D.mul_mem_left x he)
    have h2 : x - x * e = x * e' :=
      calc x - x * e = x * (e + e') - x * e := by rw [hee, mul_one]
        _ = x * e' := by rw [mul_add]; abel
    have h3 : x - x * e ∈ D' := h2 ▸ D'.mul_mem_left x he'
    have h4 : x - x * e ∈ D ⊓ D' := ⟨h1, h3⟩
    rw [hc.inf_eq_bot] at h4
    exact (sub_eq_zero.mp h4).symm
  have hee2 : e * e = e := hxe e he
  have hsemi : ∀ a b r : R, a * b = 0 → a * r * b = 0 := fun a b r hab => by
    have h1 : b * a = 0 := h35 _ _ hab
    exact h35 _ _ (by rw [← mul_assoc, h1, zero_mul])
  have hcen : ∀ r : R, e * r = r * e := fun r => by
    have h1 := hsemi e (1 - e) r (by rw [mul_sub, mul_one, hee2, sub_self])
    have h2 := hsemi (1 - e) e r (by rw [sub_mul, one_mul, hee2, sub_self])
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
    exact h1.trans h2.symm
  have hyD : y ∈ D := hID (Ideal.mem_span_singleton_self y)
  have hey : e * y = y := by rw [hcen, hxe y hyD]
  have hK : Ideal.span ({k} : Set R) ⊓ D = ⊥ := by
    by_contra hne
    apply hess _ inf_le_right hne
    rw [eq_bot_iff]
    intro z hz
    have hz' : z ∈ Ideal.span ({k} : Set R) ⊓ Ideal.span ({y} : Set R) := ⟨hz.2.1, hz.1⟩
    rwa [inf_eq_bot h] at hz'
  have hek : e * k = 0 := by
    have : e * k ∈ Ideal.span ({k} : Set R) ⊓ D :=
      ⟨Ideal.mem_span_singleton'.mpr ⟨e, rfl⟩, by rw [hcen]; exact D.mul_mem_left k he⟩
    rw [hK] at this
    exact this
  apply y_ne h
  rw [← hey, mul_y_eq_zero_of_mul_k h hek]

end DartLean
