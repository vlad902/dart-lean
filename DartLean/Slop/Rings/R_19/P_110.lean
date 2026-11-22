module

public import DartLean.Slop.Triangular.TriangularRightCS
public import DartLean.Slop.Rings.R_19.Def
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DartLean

/-- **`RING_000019` is right CS (`PROP_000110`).** `[[ℤ, ℚ], [0, ℚ]]`: the off-diagonal `ℚ` is a
simple right `ℚ`-module on which `ℤ` acts faithfully (`TriangularRightCS.P_110_right`). -/
@[dart_ring_property]
theorem P_110_right_R_19 : P_110.right R_19 :=
  TriangularRightCS.P_110_right (A := ℤ) (B := ℚ) (N := R_19N)
    (fun n m hn => ⟨(R_19N.val n)⁻¹ * R_19N.val m, by
      change R_19N.val n * ((R_19N.val n)⁻¹ * R_19N.val m) = R_19N.val m
      exact mul_inv_cancel_left₀ hn _⟩)
    (fun a ha => ⟨R_19N.of 1, by
      change (a : ℚ) • (1 : ℚ) ≠ 0
      simpa using ha⟩)

namespace R_19

open R_19

/-- A left ideal of `R_19` cut out by a condition on the entries `(a, b, n)` of `[[a, n], [0, b]]`
that is stable under sums and under left multiplication. -/
def idl (P : ℤ → ℚ → ℚ → Prop) (h0 : P 0 0 0)
    (hadd : ∀ {a b n a' b' n'}, P a b n → P a' b' n' → P (a + a') (b + b') (n + n'))
    (hmul : ∀ {a b n} (a' : ℤ) (b' n' : ℚ), P a b n → P (a' * a) (b' * b) ((a' : ℚ) * n + n' * b)) :
    Ideal R_19 where
  carrier := {x | P x.fst.1 x.fst.2 x.entry}
  zero_mem' := by
    change P (TrivSqZeroExt.fst (0 : R_19)).1 (TrivSqZeroExt.fst (0 : R_19)).2 (0 : R_19).entry
    rw [← mk_zero, fst_mk, entry_mk]
    exact h0
  add_mem' {x y} hx hy := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk y
    simp only [Set.mem_ofPred_eq, mk_add_mk, fst_mk, entry_mk] at hx hy ⊢
    exact hadd hx hy
  smul_mem' c x hx := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk c
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mk_mul_mk, fst_mk, entry_mk] at hx ⊢
    exact hmul a' b' n' hx

theorem mem_idl {P : ℤ → ℚ → ℚ → Prop} {h0 hadd hmul} {a : ℤ} {b n : ℚ} :
    mk a b n ∈ idl P h0 hadd hmul ↔ P a b n := by
  change P (mk a b n).fst.1 (mk a b n).fst.2 (mk a b n).entry ↔ _
  simp

/-- `R e₁₁ = [[ℤ, 0], [0, 0]]`. -/
def C1 : Ideal R_19 :=
  idl (fun _ b n => b = 0 ∧ n = 0) ⟨rfl, rfl⟩
    (fun h h' => ⟨by rw [h.1, h'.1, add_zero], by rw [h.2, h'.2, add_zero]⟩)
    (fun _ _ _ h => ⟨by rw [h.1, mul_zero], by rw [h.1, h.2]; ring⟩)

/-- `R e₂₂ = [[0, ℚ], [0, ℚ]]`. -/
def C2 : Ideal R_19 :=
  idl (fun a _ _ => a = 0) rfl (fun h h' => by rw [h, h', add_zero])
    (fun _ _ _ h => by rw [h, mul_zero])

/-- The graph `{[[a, a t], [0, 0]]}` of `e₁₁ ↦ t e₁₂`, a complement of `C2`. -/
def Dt (t : ℚ) : Ideal R_19 :=
  idl (fun a b n => b = 0 ∧ n = a * t) ⟨rfl, by simp⟩
    (fun h h' => ⟨by rw [h.1, h'.1, add_zero], by rw [h.2, h'.2]; push_cast; ring⟩)
    (fun _ _ _ h => ⟨by rw [h.1, mul_zero], by rw [h.1, h.2]; push_cast; ring⟩)

theorem mk_ne_zero {a : ℤ} {b n : ℚ} : mk a b n ≠ 0 ↔ ¬ (a = 0 ∧ b = 0 ∧ n = 0) := by
  rw [Ne, ← mk_zero, mk_eq_mk_iff]

theorem inf_ne_bot {K L : Ideal R_19} {z : R_19} (hK : z ∈ K) (hL : z ∈ L) (hz : z ≠ 0) :
    K ⊓ L ≠ ⊥ := fun h => hz (by
  have : z ∈ K ⊓ L := ⟨hK, hL⟩
  rwa [h, Submodule.mem_bot] at this)

/-- Two nonzero rationals have a common nonzero integer multiple. -/
theorem commensurable (q n : ℚ) (hq : q ≠ 0) : ∃ k k' : ℤ, k ≠ 0 ∧ (k : ℚ) * n = k' * q := by
  refine ⟨q.num * n.den, n.num * q.den, mul_ne_zero (Rat.num_ne_zero.mpr hq)
    (by exact_mod_cast n.den_nz), ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num q, ← Rat.mul_den_eq_num n]
  ring

/-- The essentiality engine: if `K ∋ [[0, q], [0, 0]]` (`q ≠ 0`), then `K` meets every left ideal
`L` containing a nonzero `[[a, n], [0, b]]` with `a = 0`, or with `a` arbitrary as soon as `K` also
contains some `[[a₀, n₀], [0, 0]]` with `a₀ ≠ 0`. -/
theorem ess_aux {K L : Ideal R_19} {q : ℚ} (hq : q ≠ 0) (hqK : mk 0 0 q ∈ K) {a : ℤ} {b n : ℚ}
    (hx : mk a b n ∈ L) (hx0 : mk a b n ≠ 0)
    (ha : a = 0 ∨ ∃ (a₀ : ℤ) (n₀ : ℚ), a₀ ≠ 0 ∧ mk a₀ 0 n₀ ∈ K) : K ⊓ L ≠ ⊥ := by
  by_cases hb : b = 0
  · subst hb
    by_cases ha0 : a = 0
    · subst ha0
      have hn : n ≠ 0 := fun hn => hx0 (by rw [hn, mk_zero])
      obtain ⟨k, k', hk, hkk⟩ := commensurable q n hq
      have hL := Ideal.mul_mem_left L (mk k 0 0) hx
      have hK := Ideal.mul_mem_left K (mk k' 0 0) hqK
      rw [mk_mul_mk] at hL hK
      refine inf_ne_bot (z := mk 0 0 (k * n)) ?_ ?_ ?_
      · convert hK using 1; rw [hkk]; simp
      · convert hL using 1; simp
      · rw [mk_ne_zero]; rintro ⟨-, -, h⟩
        exact (mul_ne_zero (by exact_mod_cast hk) hn) h
    · obtain ⟨a₀, n₀, ha₀, h₀⟩ := ha.resolve_left ha0
      have hL := Ideal.mul_mem_left L (mk a₀ 0 0) hx
      rw [mk_mul_mk] at hL
      have hz0 : mk (a₀ * a) (0 * 0) (a₀ * n + 0 * 0) ≠ 0 := by
        rw [mk_ne_zero]; rintro ⟨h, -, -⟩
        exact mul_ne_zero ha₀ ha0 h
      by_cases hw : (a₀ : ℚ) * n - a * n₀ = 0
      · have hK := Ideal.mul_mem_left K (mk a 0 0) h₀
        rw [mk_mul_mk] at hK
        refine inf_ne_bot ?_ hL hz0
        convert hK using 1
        rw [mk_eq_mk_iff]
        refine ⟨mul_comm _ _, rfl, ?_⟩
        linear_combination hw
      · obtain ⟨k, k', hk, hkk⟩ := commensurable q ((a₀ : ℚ) * n - a * n₀) hq
        have hK := K.add_mem (Ideal.mul_mem_left K (mk (k * a) 0 0) h₀)
          (Ideal.mul_mem_left K (mk k' 0 0) hqK)
        have hL' := Ideal.mul_mem_left L (mk k 0 0) hL
        rw [mk_mul_mk, mk_mul_mk, mk_add_mk] at hK
        rw [mk_mul_mk] at hL'
        refine inf_ne_bot hK ?_ ?_
        · convert hL' using 1
          rw [mk_eq_mk_iff]
          refine ⟨by ring, by ring, ?_⟩
          push_cast
          linear_combination (-1 : ℚ) * hkk
        · rw [mk_ne_zero]; rintro ⟨h, -, -⟩
          exact mul_ne_zero (mul_ne_zero hk ha0) ha₀ (by rw [← h]; ring)
  · have hL := Ideal.mul_mem_left L (mk 0 0 (q / b)) hx
    rw [mk_mul_mk] at hL
    refine inf_ne_bot hqK ?_ ?_
    · convert hL using 1
      rw [mk_eq_mk_iff]
      refine ⟨by ring, by ring, ?_⟩
      field_simp
      ring
    · rw [mk_ne_zero]; rintro ⟨-, -, h⟩; exact hq h

theorem isCompl_C2_C1 : IsCompl C2 C1 := by
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨h2, h1⟩
    obtain ⟨a, b, n, rfl⟩ := exists_mk z
    have ha : a = 0 := mem_idl.mp h2
    obtain ⟨hb, hn⟩ := mem_idl.mp h1
    rw [ha, hb, hn, mk_zero]
  · rw [codisjoint_iff, Ideal.eq_top_iff_one, ← mk_one,
      show mk 1 1 0 = mk 0 1 0 + mk 1 0 0 by rw [mk_add_mk]; simp]
    exact Submodule.add_mem_sup (mem_idl.mpr rfl) (mem_idl.mpr ⟨rfl, rfl⟩)

end R_19

open R_19 R_19 in
/-- **`RING_000019` is left CS (`PROP_000110`).** `_R R = C1 ⊕ C2` with `C1 = R e₁₁ ≅ ℤ` and
`C2 = R e₂₂ = [[0, ℚ], [0, ℚ]]`. For a nonzero left ideal `K`:
* if some element of `K` has `b ≠ 0`, then `C2 ⊆ K`; either `K = C2` (a summand) or `K` also
  contains some `[[a, 0], [0, 0]]`, `a ≠ 0`, and is essential in `R`;
* otherwise `K ⊆ [[ℤ, ℚ], [0, 0]]`, on which `R` acts through `ℤ`; if `K` meets `[[0, ℚ], [0, 0]]`
  it is essential in `C2` (if `K ⊆ C2`) or in `R`; if not, `K` is a rank-one subgroup inside the
  graph `{[[a, a t], [0, 0]]}` of a map `C1 → C2`, which is a summand with complement `C2`. -/
@[dart_ring_property]
theorem P_110_left_R_19 : P_110.left R_19 := by
  intro K hK
  by_cases hI : ∃ (a : ℤ) (b n : ℚ), b ≠ 0 ∧ mk a b n ∈ K
  · obtain ⟨a, b, n, hb, hm⟩ := hI
    have hC2 : ∀ c m : ℚ, mk 0 c m ∈ K := by
      intro c m
      have := Ideal.mul_mem_left K (mk 0 (c / b) (m / b)) hm
      rw [mk_mul_mk] at this
      convert this using 1
      rw [mk_eq_mk_iff]
      refine ⟨by ring, by field_simp, by field_simp; ring⟩
    by_cases hJ : ∃ (a' : ℤ) (b' n' : ℚ), a' ≠ 0 ∧ mk a' b' n' ∈ K
    · obtain ⟨a', b', n', ha', hm'⟩ := hJ
      have h0 : mk a' 0 0 ∈ K := by
        have := K.sub_mem hm' (hC2 b' n')
        convert this using 1
        rw [eq_sub_iff_add_eq, mk_add_mk]; simp
      refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun L _ hL => ?_⟩
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
      obtain ⟨x, y, w, rfl⟩ := exists_mk z
      exact ess_aux one_ne_zero (hC2 0 1) hz hz0 (Or.inr ⟨a', 0, ha', h0⟩)
    · push Not at hJ
      refine ⟨K, ⟨C1, ?_⟩, le_rfl, fun L hL hL0 => by rwa [inf_eq_right.mpr hL]⟩
      have hKC2 : K = C2 := by
        refine le_antisymm (fun z hz => ?_) (fun z hz => ?_)
        · obtain ⟨x, y, w, rfl⟩ := exists_mk z
          exact mem_idl.mpr (by_contra fun h => hJ x y w h hz)
        · obtain ⟨x, y, w, rfl⟩ := exists_mk z
          rw [mem_idl.mp hz]; exact hC2 y w
      rw [hKC2]
      exact isCompl_C2_C1
  · push Not at hI
    have hb0 : ∀ {a : ℤ} {b n : ℚ}, mk a b n ∈ K → b = 0 := fun h => by
      by_contra hb; exact hI _ _ _ hb h
    by_cases hQ : ∃ q : ℚ, q ≠ 0 ∧ mk 0 0 q ∈ K
    · obtain ⟨q, hq, hqK⟩ := hQ
      by_cases hJ : ∃ (a₀ : ℤ) (n₀ : ℚ), a₀ ≠ 0 ∧ mk a₀ 0 n₀ ∈ K
      · refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun L _ hL => ?_⟩
        obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
        obtain ⟨x, y, w, rfl⟩ := exists_mk z
        exact ess_aux hq hqK hz hz0 (Or.inr hJ)
      · push Not at hJ
        have hKC2 : K ≤ C2 := fun z hz => by
          obtain ⟨x, y, w, rfl⟩ := exists_mk z
          have := hb0 hz
          subst this
          exact mem_idl.mpr (by_contra fun h => hJ x w h hz)
        refine ⟨C2, ⟨C1, isCompl_C2_C1⟩, hKC2, fun L hLC2 hL => ?_⟩
        obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
        obtain ⟨x, y, w, rfl⟩ := exists_mk z
        exact ess_aux hq hqK hz hz0 (Or.inl (mem_idl.mp (hLC2 hz)))
    · push Not at hQ
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      obtain ⟨d, b₀, n₀, rfl⟩ := exists_mk z
      have hb₀ := hb0 hz
      subst hb₀
      have hd : d ≠ 0 := by
        rintro rfl
        by_cases hn₀ : n₀ = 0
        · exact hz0 (by rw [hn₀, mk_zero])
        · exact hQ n₀ hn₀ hz
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      set t : ℚ := n₀ / d with ht
      have hKD : K ≤ Dt t := fun x hx => by
        obtain ⟨a, b, n, rfl⟩ := exists_mk x
        have hb := hb0 hx
        subst hb
        refine mem_idl.mpr ⟨rfl, ?_⟩
        have h1 := K.sub_mem (Ideal.mul_mem_left K (mk a 0 0) hz) (Ideal.mul_mem_left K (mk d 0 0) hx)
        rw [mk_mul_mk, mk_mul_mk] at h1
        have h2 : mk (a * d) (0 * 0) (a * n₀ + 0 * 0) - mk (d * a) (0 * 0) (d * n + 0 * 0) =
            mk 0 0 (a * n₀ - d * n) := by
          rw [sub_eq_iff_eq_add, mk_add_mk]; congr 1 <;> ring
        rw [h2] at h1
        by_contra hne
        refine hQ _ ?_ h1
        intro h
        apply hne
        rw [ht]
        field_simp
        linear_combination -h
      refine ⟨Dt t, ⟨C2, ?_⟩, hKD, fun L hLD hL => ?_⟩
      · constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          rintro w ⟨h1, h2⟩
          obtain ⟨a, b, n, rfl⟩ := exists_mk w
          obtain ⟨hb, hn⟩ := mem_idl.mp h1
          have ha : a = 0 := mem_idl.mp h2
          rw [hb, hn, ha]; simp
        · rw [codisjoint_iff, Ideal.eq_top_iff_one, ← mk_one,
            show mk 1 1 0 = mk 1 0 t + mk 0 1 (-t) by rw [mk_add_mk]; simp]
          exact Submodule.add_mem_sup (mem_idl.mpr ⟨rfl, by simp⟩) (mem_idl.mpr rfl)
      · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
        obtain ⟨m, b, n, rfl⟩ := exists_mk w
        obtain ⟨hb, hn⟩ := mem_idl.mp (hLD hw)
        subst hb hn
        have hm : m ≠ 0 := by
          rintro rfl; exact hw0 (by simp)
        have hL' := Ideal.mul_mem_left L (mk d 0 0) hw
        have hK' := Ideal.mul_mem_left K (mk m 0 0) hz
        rw [mk_mul_mk] at hL' hK'
        refine inf_ne_bot hK' ?_ ?_
        · convert hL' using 1
          rw [mk_eq_mk_iff]
          refine ⟨mul_comm _ _, rfl, ?_⟩
          rw [ht]; field_simp
        · rw [mk_ne_zero]; rintro ⟨h, -, -⟩
          exact mul_ne_zero hm hd h

end DartLean
