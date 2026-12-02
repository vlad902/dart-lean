module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_206

/-! # A top-simple directly infinite Baer ring lacks invariant basis number

A one-sided inverse splits off a nonzero idempotent defect. A simple Jacobson quotient
gives a finite fullness equation for that defect, so finitely many of its orthogonal translates
supply a split copy of two regular modules in one regular module. In the Baer ring,
take the least summand containing the iterates of the complementary summand. It is the
direct sum of its shifted image and that complement. The shift on this summand and
the identity on the remaining summand give an isomorphism of the two free modules.
This also gives the simple-ring case, since a simple ring has simple Jacobson quotient.

The fullness argument is the Jacobson-quotient analogue of Clark–Huynh,
*Simple rings with injectivity conditions on one-sided ideals*, Lemma 2.1.
-/

@[expose] public section

namespace DartLean
namespace TopSimpleBaerIBN

variable {R : Type*} [Ring R]

private theorem left_ann_projection (hB : P_7 R) (S : Set R) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x : R, (∀ a ∈ S, x * a = 0) ↔ x * e = x := by
  obtain ⟨e, he, h⟩ := (P7.isCompl_iff_eq_span (leftAnnihilator S)).mp (hB S)
  refine ⟨e, he, fun x => ?_⟩
  rw [← mem_leftAnnihilator, h, Ideal.mem_span_singleton']
  exact ⟨by rintro ⟨y, rfl⟩; rw [mul_assoc, he.eq], fun hx => ⟨x, hx⟩⟩

private theorem powers_cancel {x y : R} (h : x * y = 1) (n : ℕ) : x ^ n * y ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' x, pow_succ y, mul_assoc x, ← mul_assoc (x ^ n), ih, one_mul, h]

private theorem left_defect_zero {x e : R} (h : x * e = 0) {n : ℕ} (hn : 0 < n) :
    x ^ n * e = 0 := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [pow_add, pow_one, mul_assoc, h, mul_zero]

private theorem right_defect_zero {y e : R} (h : e * y = 0) {n : ℕ} (hn : 0 < n) :
    e * y ^ n = 0 := by
  conv_lhs => rw [show n = 1 + (n - 1) by omega]
  rw [pow_add, pow_one, ← mul_assoc, h, zero_mul]

private theorem powers_cancel_left {x y : R} (h : x * y = 1) {i j : ℕ} (hij : i ≤ j) :
    x ^ i * y ^ j = y ^ (j - i) := by
  have heq : y ^ j = y ^ i * y ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [heq, ← mul_assoc, powers_cancel h, one_mul]

private theorem powers_cancel_right {x y : R} (h : x * y = 1) {i j : ℕ} (hij : j ≤ i) :
    x ^ i * y ^ j = x ^ (i - j) := by
  have heq : x ^ i = x ^ (i - j) * x ^ j := by rw [← pow_add]; congr 1; omega
  rw [heq, mul_assoc, powers_cancel h, mul_one]

private theorem defect_translate {x y : R} (h : x * y = 1) {e : R}
    (hex : x * e = 0) (hey : e * y = 0) (i j : ℕ) :
    e * x ^ i * y ^ j * e = if i = j then e * e else 0 := by
  rw [mul_assoc e]
  split_ifs with hij
  · subst j
    rw [powers_cancel h, mul_one]
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [powers_cancel_left h hlt.le, right_defect_zero hey (by omega), zero_mul]
    · rw [powers_cancel_right h hlt.le, mul_assoc, left_defect_zero hex (by omega), mul_zero]

private theorem exists_two_splits (hS : P_29 R) (hInf : ¬ P_41 R) :
    ∃ a b c d : R, a * b = 1 ∧ c * d = 1 ∧ a * d = 0 ∧ c * b = 0 := by
  classical
  change ¬ IsDedekindFiniteMonoid R at hInf
  rw [isDedekindFiniteMonoid_iff] at hInf
  push Not at hInf
  obtain ⟨x, y, hxy, hyx⟩ := hInf
  let e := 1 - y * x
  have he : IsIdempotentElem e := by
    refine IsIdempotentElem.one_sub ?_
    change y * x * (y * x) = y * x
    rw [mul_assoc y, ← mul_assoc x, hxy, one_mul]
  have hne : e ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
  have hxe : x * e = 0 := by
    dsimp [e]
    rw [mul_sub, mul_one, ← mul_assoc, hxy, one_mul, sub_self]
  have hey : e * y = 0 := by
    dsimp [e]
    rw [sub_mul, one_mul, mul_assoc, hxy, mul_one, sub_self]
  obtain ⟨n, α, β, hsum⟩ :=
    exists_sum_eq_one_of_isSimpleRing_quotient_jacobson hS he hne
  let c : R := ∑ i : Fin n, α i * e * x ^ i.val
  let d : R := ∑ i : Fin n, y ^ i.val * e * β i
  have hdiag (i : Fin n) : e * x ^ i.val * d = e * β i := by
    dsimp [d]
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, ← mul_assoc, defect_translate hxy hxe hey, ite_eq_left rfl, he.eq]
    · intro j _ hj
      rw [← mul_assoc, ← mul_assoc, defect_translate hxy hxe hey,
        ite_eq_right (fun h => hj (Fin.ext h.symm)), zero_mul]
    · simp
  refine ⟨x ^ n, y ^ n, c, d, powers_cancel hxy n, ?_, ?_, ?_⟩
  · dsimp [c]
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc (α i), mul_assoc (α i), hdiag, ← mul_assoc]
  · dsimp [d]
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc x ^ n * (y ^ i.val * e * β i) = (x ^ n * y ^ i.val) * e * β i := by noncomm_ring
      _ = 0 := by
        rw [powers_cancel_right hxy i.isLt.le, left_defect_zero hxe (by have := i.isLt; omega),
          zero_mul]
  · dsimp [c]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc α i * e * x ^ i.val * y ^ n = α i * (e * (x ^ i.val * y ^ n)) := by noncomm_ring
      _ = 0 := by
        rw [powers_cancel_left hxy i.isLt.le, right_defect_zero hey (by have := i.isLt; omega),
          mul_zero]

private theorem absorbs_summand (hB : P_7 R) {t u f : R}
    (htu : t * u = 1) (hf : IsIdempotentElem f) (htf : t * f = t) (hfu : f * u = u) :
    ∃ s v : R, s * v = 1 ∧ v * s = f := by
  let g := 1 - f
  have hg : IsIdempotentElem g := hf.one_sub
  have hgu : g * u = 0 := by dsimp [g]; rw [sub_mul, one_mul, hfu, sub_self]
  have htg : t * g = 0 := by dsimp [g]; rw [mul_sub, mul_one, htf, sub_self]
  let w (n : ℕ) := g * t ^ n
  let S : Set R := {r | ∃ e : R, IsIdempotentElem e ∧ (∀ n, w n * e = w n) ∧ r = 1 - e}
  obtain ⟨h, hh, hmin⟩ := left_ann_projection hB S
  have hfix (n : ℕ) : w n * h = w n := (hmin _).mp (by
    rintro r ⟨e, _, he, rfl⟩
    rw [mul_sub, mul_one, he, sub_self])
  have hleast {e : R} (he : IsIdempotentElem e) (hw : ∀ n, w n * e = w n) : h * e = h := by
    have := (hmin h).mpr hh.eq (1 - e) ⟨e, he, hw, rfl⟩
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at this
  let k := u * h * t
  have hku : k * u = u * h := by dsimp [k]; rw [mul_assoc, htu, mul_one]
  have hk : IsIdempotentElem k := by
    change k * k = k
    rw [show k * k = (k * u) * h * t by dsimp [k]; noncomm_ring,
      hku, mul_assoc u, hh.eq]
  have hgk : g * k = 0 := by dsimp [k]; rw [← mul_assoc, ← mul_assoc, hgu, zero_mul, zero_mul]
  have hkg : k * g = 0 := by dsimp [k]; rw [mul_assoc, htg, mul_zero]
  let p := g + k
  have hp : IsIdempotentElem p := by
    change (g + k) * (g + k) = g + k
    rw [mul_add, add_mul, add_mul, hg.eq, hk.eq, hgk, hkg, zero_add, add_zero]
  have hwp : ∀ n, w n * p = w n := by
    intro n
    cases n with
    | zero => simp [w, p, hg.eq, mul_add, hgk]
    | succ n =>
      have hw₁ : w (n + 1) = w n * t := by simp [w, pow_succ, mul_assoc]
      have hw₂ : w n * t * k = w n * t := by
        dsimp [k]
        rw [← mul_assoc, ← mul_assoc, mul_assoc (w n) t u, htu, mul_one, hfix]
      rw [hw₁, show p = g + k by rfl, mul_add, mul_assoc (w n) t g, htg, mul_zero, zero_add, hw₂]
  have hhp : h * p = h := hleast hp hwp
  obtain ⟨l, hl, hlAnn⟩ := left_ann_projection hB {t * (1 - h)}
  have hlFix (z : R) : z * l = z ↔ z * t * h = z * t := by
    rw [← hlAnn, Set.forall_mem_singleton, ← mul_assoc, mul_sub, mul_one, sub_eq_zero, eq_comm]
  have hhl : h * l = h := hleast hl fun n =>
    (hlFix (w n)).mpr (by simpa only [w, pow_succ, ← mul_assoc] using hfix (n + 1))
  have hkh : k * h = k := by dsimp [k]; rw [mul_assoc (u * h), mul_assoc u, ← mul_assoc h, (hlFix h).mp hhl, ← mul_assoc]
  have hph : p * h = p := by
    have hgh : g * h = g := by simpa [w] using hfix 0
    dsimp [p]
    rw [add_mul, hgh, hkh]
  let r := f - k
  have hfk : f * k = k := by dsimp [k]; rw [← mul_assoc, ← mul_assoc, hfu]
  have hkf : k * f = k := by dsimp [k]; rw [mul_assoc, htf]
  have hrr : r * r = r := by
    dsimp [r]
    rw [sub_mul, mul_sub, mul_sub, hf.eq, hfk, hkf, hk.eq, sub_self, sub_zero]
  have hrp : r * p = 0 := by
    have hfg : f * g = 0 := by dsimp [g]; rw [mul_sub, mul_one, hf.eq, sub_self]
    change (f - k) * (g + k) = 0
    rw [sub_mul, mul_add, mul_add, hfg, hkg, hfk, hk.eq, sub_self]
  have hpr : p * r = 0 := by
    have hgf : g * f = 0 := by dsimp [g]; rw [sub_mul, one_mul, hf.eq, sub_self]
    change (g + k) * (f - k) = 0
    rw [mul_sub, add_mul, add_mul, hgf, hgk, hkf, hk.eq, sub_self]
  have hptk : (p * t) * k = p * t := by
    calc (p * t) * k = p * (t * u) * h * t := by dsimp [k]; noncomm_ring
      _ = p * t := by rw [htu, mul_one, hph]
  have hkup : (k * u) * p = k * u := by rw [hku, mul_assoc, hhp]
  have hrk : r * k = 0 := by dsimp [r]; rw [sub_mul, hfk, hk.eq, sub_self]
  have hkr : k * r = 0 := by dsimp [r]; rw [mul_sub, hkf, hk.eq, sub_self]
  have hptu : (p * t) * (k * u) = p := by
    rw [← mul_assoc, hptk, mul_assoc, htu, mul_one]
  have hkut : (k * u) * (p * t) = k := by
    rw [← mul_assoc, hkup, hku]
  have hptr : (p * t) * r = 0 := by rw [← hptk, mul_assoc, hkr, mul_zero]
  have hrku : r * (k * u) = 0 := by rw [← mul_assoc, hrk, zero_mul]
  have hkur : (k * u) * r = 0 := by rw [← hkup, mul_assoc, hpr, mul_zero]
  have hrpt : r * (p * t) = 0 := by rw [← mul_assoc, hrp, zero_mul]
  refine ⟨p * t + r, k * u + r, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hptu, hptr, hrku, hrr, add_zero, zero_add]
    dsimp [p, r, g]
    abel
  · rw [add_mul, mul_add, mul_add, hkut, hkur, hrpt, hrr, add_zero, zero_add]
    dsimp [r]
    abel

private theorem not_ibn_of_pairs {a b c d : R} (hab : a * b = 1) (hcd : c * d = 1)
    (had : a * d = 0) (hcb : c * b = 0) (hrest : b * a + d * c = 1) : ¬ P_44 R := by
  let E : (R × R) ≃ₗ[R] R :=
    { toFun := fun x => x.1 * a + x.2 * c
      invFun := fun x => (x * b, x * d)
      left_inv := fun x => Prod.ext
        (by simp [add_mul, mul_assoc, hab, hcb])
        (by simp [add_mul, mul_assoc, had, hcd])
      right_inv := fun x => by
        change x * b * a + x * d * c = x
        rw [mul_assoc, mul_assoc, ← mul_add, hrest, mul_one]
      map_add' := fun x y => by
        change (x.1 + y.1) * a + (x.2 + y.2) * c = (x.1 * a + x.2 * c) + (y.1 * a + y.2 * c)
        noncomm_ring
      map_smul' := fun r x => by
        change (r * x.1) * a + (r * x.2) * c = r * (x.1 * a + x.2 * c)
        noncomm_ring }
  intro h
  have e := (LinearEquiv.finTwoArrow R R).trans (E.trans (LinearEquiv.funUnique (Fin 1) R R).symm)
  exact (by decide : (2 : ℕ) ≠ 1) ((invariantBasisNumber_iff R).mp h e)

theorem not_ibn (hS : P_29 R) (hB : P_7 R) (hInf : ¬ P_41 R) : ¬ P_44 R := by
  obtain ⟨a, b, c, d, hab, hcd, had, hcb⟩ := exists_two_splits hS hInf
  let f := b * a + d * c
  have haf : a * f = a := by
    dsimp [f]
    rw [mul_add, ← mul_assoc, hab, one_mul, ← mul_assoc, had, zero_mul, add_zero]
  have hcf : c * f = c := by
    dsimp [f]
    rw [mul_add, ← mul_assoc, hcb, zero_mul, ← mul_assoc, hcd, one_mul, zero_add]
  have hfb : f * b = b := by
    dsimp [f]
    rw [add_mul, mul_assoc, hab, mul_one, mul_assoc, hcb, mul_zero, add_zero]
  have hf : IsIdempotentElem f := by
    change (b * a + d * c) * f = f
    rw [add_mul, mul_assoc, haf, mul_assoc, hcf]
  obtain ⟨s, v, hsv, hvs⟩ := absorbs_summand hB hab hf haf hfb
  refine not_ibn_of_pairs (a := a * v) (b := s * b) (c := c * v) (d := s * d) ?_ ?_ ?_ ?_ ?_
  · rw [show (a * v) * (s * b) = a * (v * s) * b by noncomm_ring, hvs, haf, hab]
  · rw [show (c * v) * (s * d) = c * (v * s) * d by noncomm_ring, hvs, hcf, hcd]
  · rw [show (a * v) * (s * d) = a * (v * s) * d by noncomm_ring, hvs, haf, had]
  · rw [show (c * v) * (s * b) = c * (v * s) * b by noncomm_ring, hvs, hcf, hcb]
  · rw [show (s * b) * (a * v) + (s * d) * (c * v) = s * f * v by dsimp [f]; noncomm_ring,
      ← hvs, ← mul_assoc, hsv, one_mul, hsv]

end TopSimpleBaerIBN

/-- A directly infinite Baer ring with simple Jacobson quotient lacks invariant basis number. -/
@[dart_ring_theorem]
theorem T_101800 {R : Type*} [Ring R] : P_29 R ∧ P_7 R ∧ ¬ P_41 R → ¬ P_44 R :=
  fun ⟨hS, hB, hInf⟩ => TopSimpleBaerIBN.not_ibn hS hB hInf

/-- A simple directly infinite Baer ring lacks invariant basis number. -/
theorem T_101800_of_simple {R : Type*} [Ring R] : P_3 R ∧ P_7 R ∧ ¬ P_41 R → ¬ P_44 R :=
  fun ⟨hS, hB, hInf⟩ => T_101800 ⟨(T_206.mp hS).2, hB, hInf⟩

end DartLean
