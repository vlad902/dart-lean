module

public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.RingProperties.P_47.Def


@[expose] public section

universe u

namespace DartLean

/-! # `T_100560` — a right distributive exchange ring is right Ore

It generalizes `T_100527` (semiperfect ∧ right distributive ⟹ right Ore), since semiperfect
rings are exchange rings; it also covers clean and semiregular rings.

**Source.**  No published source is known; the proof is this project's own.  Ingredients:
* A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer (1998), 1.17 (Stephenson's
  criterion: `R` is right distributive iff for all `u, v` there is `α` with `uα ∈ vR` and
  `v(1 - α) ∈ uR`) and 5.14(1) (idempotents of a distributive ring are central);
* W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. 229 (1977)
  269–278, Prop. 1.1 (the exchange condition is left-right symmetric; formalized in `P47`);
* G. Marks and R. Mazurek, *Annelidan rings*, Forum Math. 28 (2016) 923–941, Theorem 3.1 (the
  `xax` argument: in a right chain ring the right zero-divisors form an ideal).

One could glue local data over the Pierce
stalks of `R` with a Stone-space compactness argument.  The proof below is a direct finite
version of that: every case split of the local argument is realized by **one** central idempotent
from the exchange property, so no stalks or compactness are needed.

**Proof** (left-handed; the right-handed rule is the same in `Rᵐᵒᵖ`, as `P_47` is symmetric).
Let `R` be left distributive and exchange.  All idempotents are central, and then a one-sided
inverse inside a corner `eR` is two-sided (`corner_inv_comm`).  For `α ∈ R` the left exchange
condition gives an idempotent `e ∈ Rα` with `1 - e ∈ R(1 - α)` (`exists_idem_split`).

1. *Left zero-divisors are closed under right multiplication* (`exists_mul_mul_eq_zero`): if
   `ab = 0`, `b ≠ 0`, then for every `x` some `0 ≠ c ∈ Rb` has `axc = 0`.  This is the
   Marks–Mazurek argument with the local dichotomies replaced by idempotent splittings.  Put
   `y = xax` and split `-y`: `e ∈ R(-y)`, `1 - e ∈ R(1 + y)`.
   * On `e`, `y` is invertible in the corner `eR`, which forces `e = (xwx)a`, so `eb = 0`.
   * On `g = 1 - e`, `v = 1 + y` is invertible in `gR`.  Stephenson for `(a, av)` and a
     split `h ∈ Rα`, `1 - h ∈ R(1 - α)` give: if `(1 - h)b ≠ 0`, `c = (1 - h)b` has `ac = ayc = 0`;
     otherwise `c = v⁻¹b ≠ 0` has `ac = avc = 0`.  So `ac = ayc = 0` with `0 ≠ c ∈ Rb`.
   * Then either `axc = 0`, or `c' = axc ≠ 0` has `axc' = ayc = 0`.
2. *The Ore condition.*  Let `s` be regular and `r ∈ R`.  Stephenson for `(s, r)`:
   `αs = cr`, `(1 - α)r = ds`; split `e = xα`, `1 - e = y(1 - α)`.  With `u = exc`:
   `s' = (1 - e) + u`, `r' = yd + e` satisfy `s'r = r's`, because `ur = es`.
   * `ts' = 0 ⟹ tu = 0 = t(1 - e) ⟹ tes = tur = 0 ⟹ te = 0 ⟹ t = 0`.
   * `s't = 0 ⟹ ut = 0 = (1 - e)t`.  If `t ≠ 0`, step 1 gives `0 ≠ c ∈ Rt ⊆ eR` with
     `0 = urc = esc = s(ec)`, so `c = ec = 0`: contradiction.
   So `s'` is regular.  ∎
-/

namespace DistributiveExchange

variable {R : Type u} [Ring R]

/-- In a ring whose idempotents are central, a one-sided inverse inside a corner `eR` is two-sided:
`p q = e` with `p, q ∈ eR` forces `q p = e`. -/
theorem corner_inv_comm (hcen : ∀ f : R, IsIdempotentElem f → ∀ z : R, f * z = z * f) {e p q : R}
    (he : IsIdempotentElem e) (hep : e * p = p) (hpq : p * q = e) : q * p = e := by
  have hpe : p * e = p := by rw [← hcen e he, hep]
  have hg : IsIdempotentElem (q * p) := by
    change q * p * (q * p) = q * p
    calc q * p * (q * p) = q * (p * q) * p := by noncomm_ring
      _ = q * p := by rw [hpq, mul_assoc, hep]
  have h1 : p * (q * p) * q = e := by
    calc p * (q * p) * q = (p * q) * (p * q) := by noncomm_ring
      _ = e := by rw [hpq, he.eq]
  have h2 : p * (q * p) * q = q * p := by
    calc p * (q * p) * q = (q * p) * p * q := by rw [hcen _ hg p]
      _ = q * p * (p * q) := by noncomm_ring
      _ = q * p := by rw [hpq, mul_assoc, hpe]
  rw [← h2, h1]

/-- The exchange property, left-handed and specialised: for every `α` there is an idempotent
`e = x α` with `1 - e = y (1 - α)`. -/
theorem exists_idem_split (hex : P_47 R) (α : R) :
    ∃ e x y : R, IsIdempotentElem e ∧ x * α = e ∧ y * (1 - α) = 1 - e := by
  obtain ⟨x, y, he, -, hsum⟩ := P47.left_exchange_of_right (add_sub_cancel α 1) (hex _ _
    (add_sub_cancel α 1))
  exact ⟨x * α, x, y, he, rfl, eq_sub_of_add_eq' hsum⟩

variable (hcen : ∀ f : R, IsIdempotentElem f → ∀ z : R, f * z = z * f)
  (hstep : ∀ u v : R, ∃ α c d : R, α * u = c * v ∧ (1 - α) * v = d * u)
  (hsplit : ∀ α : R, ∃ e x y : R, IsIdempotentElem e ∧ x * α = e ∧ y * (1 - α) = 1 - e)
include hcen hstep hsplit

/-- **Step 1** (Marks–Mazurek's `xax` argument, globalized by idempotent splittings).  If `ab = 0`
with `b ≠ 0`, then for every `x` there is `m` with `mb ≠ 0` and `ax(mb) = 0`. -/
theorem exists_mul_mul_eq_zero {a b : R} (hab : a * b = 0) (hb : b ≠ 0) (x : R) :
    ∃ m : R, m * b ≠ 0 ∧ a * x * (m * b) = 0 := by
  set y := x * a * x with hy
  -- a nonzero `c = m b` with `a c = 0` and `a y c = 0`
  obtain ⟨m, hmb, hac, hayc⟩ : ∃ m : R, m * b ≠ 0 ∧ a * (m * b) = 0 ∧ a * y * (m * b) = 0 := by
    obtain ⟨e, p, q, he, hpe, hqe⟩ := hsplit (-y)
    have hce := hcen e he
    by_cases heb : e * b = 0
    · -- on `g = 1 - e`, `v = 1 + y` is invertible
      set g := 1 - e with hg
      have hgi : IsIdempotentElem g := he.one_sub
      have hcg := hcen g hgi
      set v := 1 + y with hv
      have hgb : g * b = b := by rw [hg, sub_mul, one_mul, heb, sub_zero]
      have hqv0 : q * v = g := by rw [← hqe, hv, sub_neg_eq_add]
      have hqv : (g * q) * (g * v) = g := by
        calc g * q * (g * v) = g * (q * g) * v := by noncomm_ring
          _ = g * (g * q) * v := by rw [← hcg q]
          _ = g * g * (q * v) := by noncomm_ring
          _ = g := by rw [hqv0, hgi.eq, hgi.eq]
      have hvq : (g * v) * (g * q) = g :=
        corner_inv_comm hcen hgi (by rw [← mul_assoc, hgi.eq]) hqv
      have hvqb : v * (g * q * b) = b := by
        calc v * (g * q * b) = v * (g * q * (g * b)) := by rw [hgb]
          _ = v * (g * (q * g)) * b := by noncomm_ring
          _ = v * (g * (g * q)) * b := by rw [← hcg q]
          _ = (v * g) * (g * q) * b := by noncomm_ring
          _ = (g * v) * (g * q) * b := by rw [← hcg v]
          _ = b := by rw [hvq, hgb]
      obtain ⟨α, c₁, d₁, h1, h2⟩ := hstep a (a * v)
      obtain ⟨h, z, z', hh, hzh, hz'h⟩ := hsplit α
      have hch := hcen h hh
      have hayv : ∀ w : R, a * y * w = a * v * w - a * w := fun w => by rw [hv]; noncomm_ring
      by_cases hhb : (1 - h) * b = 0
      · have hbh : h * b = b := by rw [sub_mul, one_mul, sub_eq_zero] at hhb; exact hhb.symm
        have hav : a * v * (g * q * b) = 0 := by rw [mul_assoc a v, hvqb, hab]
        have ha0 : a * (g * q * b) = 0 := by
          calc a * (g * q * b) = a * (g * q * (h * b)) := by rw [hbh]
            _ = a * ((g * q) * h) * b := by noncomm_ring
            _ = a * (h * (g * q)) * b := by rw [← hch (g * q)]
            _ = (a * h) * (g * q * b) := by noncomm_ring
            _ = h * a * (g * q * b) := by rw [← hch a]
            _ = z * c₁ * (a * v * (g * q * b)) := by
              rw [← hzh, mul_assoc z α a, h1]; noncomm_ring
            _ = 0 := by rw [hav, mul_zero]
        refine ⟨g * q, fun h0 => hb ?_, ha0, ?_⟩
        · rw [← hvqb, h0, mul_zero]
        · rw [hayv, hav, ha0, sub_zero]
      · have ha0 : a * ((1 - h) * b) = 0 := by
          rw [← mul_assoc, ← hcen _ hh.one_sub a, mul_assoc, hab, mul_zero]
        refine ⟨1 - h, hhb, ha0, ?_⟩
        rw [hayv, ha0, sub_zero]
        calc a * v * ((1 - h) * b) = (a * v) * (1 - h) * b := by noncomm_ring
          _ = (1 - h) * (a * v) * b := by rw [hcen _ hh.one_sub (a * v)]
          _ = z' * ((1 - α) * (a * v)) * b := by rw [← hz'h]; noncomm_ring
          _ = 0 := by rw [h2, mul_assoc, mul_assoc, hab, mul_zero, mul_zero]
    · -- on `e`, `y` is invertible in the corner, so `e ∈ R a` kills `b`
      exfalso
      apply heb
      set w := e * -p with hw
      have hwy : w * y = e := by
        rw [hw, mul_assoc, neg_mul, ← mul_neg, hpe, he.eq]
      have hew : e * w = w := by rw [hw, ← mul_assoc, he.eq]
      have hwe : w * e = w := by rw [← hce, hew]
      have hyw' : y * w = e := corner_inv_comm hcen he hew hwy
      -- `w x a = a x w`, then `x w x a = y w = e`
      have hwxa : w * x * a = a * x * w := by
        calc w * x * a = (w * e) * x * a := by rw [hwe]
          _ = w * (e * x) * a := by noncomm_ring
          _ = w * (x * e) * a := by rw [hce x]
          _ = w * x * (e * a) := by noncomm_ring
          _ = w * x * a * e := by rw [hce a]; noncomm_ring
          _ = w * x * a * (x * (a * x * w)) := by rw [← hyw', hy]; noncomm_ring
          _ = (w * (x * a * x)) * (a * x * w) := by noncomm_ring
          _ = e * (a * x * w) := by rw [← hy, hwy]
          _ = a * x * w := by rw [hce, mul_assoc, hwe]
      have hxwxa : x * w * x * a = e := by
        calc x * w * x * a = x * (w * x * a) := by noncomm_ring
          _ = (x * a * x) * w := by rw [hwxa]; noncomm_ring
          _ = e := by rw [← hy, hyw']
      rw [← hxwxa, mul_assoc, hab, mul_zero]
  by_cases hxc : a * x * (m * b) = 0
  · exact ⟨m, hmb, hxc⟩
  · refine ⟨a * x * m, by rwa [mul_assoc], ?_⟩
    rw [← hayc, hy]; noncomm_ring

/-- **Step 2**: the left Ore condition, element form. -/
theorem exists_ore (r : R) {s : R} (hs : s ∈ nonZeroDivisors R) :
    ∃ s' ∈ nonZeroDivisors R, ∃ r', s' * r = r' * s := by
  have hsl : ∀ c, c * s = 0 → c = 0 := fun c h => (mem_nonZeroDivisors_iff.mp hs).2 c h
  have hsr : ∀ c, s * c = 0 → c = 0 := fun c h => (mem_nonZeroDivisors_iff.mp hs).1 c h
  obtain ⟨α, c, d, h1, h2⟩ := hstep s r
  obtain ⟨e, x, y, he, hxe, hye⟩ := hsplit α
  have hce := hcen e he
  have hee : e * e = e := he.eq
  set u := e * x * c with hu
  have hur : u * r = e * s := by rw [hu, mul_assoc, mul_assoc, ← h1, ← mul_assoc x, hxe,
    ← mul_assoc, hee]
  have heu : e * u = u := by rw [hu, ← mul_assoc, ← mul_assoc, hee]
  have hue : u * e = u := by rw [← hce, heu]
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have h1e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  refine ⟨(1 - e) + u, ?_, y * d + e, ?_⟩
  · rw [mem_nonZeroDivisors_iff]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h1u : (1 - e) * u = 0 := by rw [← heu, ← mul_assoc, h1e, zero_mul]
      have hut : u * t = 0 := by
        calc u * t = e * ((1 - e + u) * t) := by rw [← mul_assoc, mul_add, he1, heu, zero_add]
          _ = 0 := by rw [ht, mul_zero]
      have het : (1 - e) * t = 0 := by
        calc (1 - e) * t = (1 - e) * ((1 - e + u) * t) := by
              rw [← mul_assoc, mul_add, he.one_sub.eq, h1u, add_zero]
          _ = 0 := by rw [ht, mul_zero]
      have hte : e * t = t := by rw [sub_mul, one_mul, sub_eq_zero] at het; exact het.symm
      by_contra ht0
      obtain ⟨m, hm0, hm⟩ := exists_mul_mul_eq_zero hcen hstep hsplit hut ht0 r
      apply hm0
      apply hsr
      calc s * (m * t) = s * (e * (m * t)) := by rw [← mul_assoc e, hce m, mul_assoc, hte]
        _ = u * r * (m * t) := by rw [← mul_assoc, ← hce s, hur]
        _ = 0 := hm
    · have htu : t * u = 0 := by
        calc t * u = t * ((1 - e + u) * e) := by rw [add_mul, h1e, hue, zero_add]
          _ = 0 := by rw [← mul_assoc, ht, zero_mul]
      have hu1 : u * (1 - e) = 0 := by rw [← hue, mul_assoc, he1, mul_zero]
      have hte : t * (1 - e) = 0 := by
        calc t * (1 - e) = t * ((1 - e + u) * (1 - e)) := by
              rw [add_mul, he.one_sub.eq, hu1, add_zero]
          _ = 0 := by rw [← mul_assoc, ht, zero_mul]
      have hte' : t * e = 0 := hsl _ (by rw [mul_assoc, ← hur, ← mul_assoc, htu, zero_mul])
      calc t = t * (1 - e) + t * e := by noncomm_ring
        _ = 0 := by rw [hte, hte', add_zero]
  · calc (1 - e + u) * r = (1 - e) * r + u * r := add_mul _ _ _
      _ = y * (1 - α) * r + e * s := by rw [hur, ← hye]
      _ = y * d * s + e * s := by rw [mul_assoc y, h2, ← mul_assoc]
      _ = (y * d + e) * s := (add_mul _ _ _).symm

end DistributiveExchange

open DistributiveExchange

variable {R : Type u} [Ring R]

/-- **T_100560, left-handed version** (side codes `2:104 ∧ 0:47 ⟹ 2:94`):
left distributive ∧ exchange ⟹ left Ore. -/
theorem T_100560_left : P_104.left R ∧ P_47 R → P_94.left R := fun ⟨hd, hex⟩ =>
  SerialOre.P_94_left_of_forall_exists fun r _ hs =>
    exists_ore (fun _ he z => DistributiveHelpers.idem_comm hd he z)
      (DistributiveHelpers.exists_stephenson hd) (exists_idem_split hex) r hs

/-- **T_100560** (matching `T_100560/LOG.yaml`, side codes `3:104 ∧ 0:47 ⟹ 3:94`):
*right distributive ∧ exchange ⟹ right Ore.* -/
@[dart_ring_theorem]
theorem T_100560 : P_104.right R ∧ P_47 R → P_94.right R := fun ⟨hd, hex⟩ =>
  T_100560_left (R := Rᵐᵒᵖ) ⟨hd, (SymmetricRingProperty.symmetric_iff' R P_47).mp hex⟩

end DartLean
