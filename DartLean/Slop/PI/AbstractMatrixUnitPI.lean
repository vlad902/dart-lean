module

public import DartLean.Slop.PI.PIFreeAlgebra
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace DartLean

universe u v

/-! # A base-free matrix-unit engine for refuting `PROP_000051`

The classical argument — "a ring carrying `ω × ω` matrix units satisfies no polynomial identity"
— used to be hard-wired to the model `Module.End ℚ (ℕ →₀ ℚ)`, with the separating functional
reading off a **rational** matrix entry.  That blocked every ring whose base field is not an
extension of `ℚ` (`RING_000067`, over a field of characteristic `2`) or is a free parameter
(`RING_000080`, over an arbitrary field `F`).

This file is the argument over an arbitrary base, and in fact needs *no base at all*: the
separating functional is taken to be

  `ψ x = E₀₀ · φ x · E_{dd}`,

valued in the ring where the matrix units live, so the only inputs are the matrix-unit relations
themselves.  Two independent generalizations over the old ℚ-model engine:

* the codomain of the separating functional is an arbitrary `AddCommGroup`
  (`P51.not_P_51_of_separatingFunctional`), and
* only **finitely many** matrix units are needed at a time: refuting an identity whose monic word
  has length `d` uses a system of `(d+1) × (d+1)` matrix units, so the hypothesis is DART's own
  reason text — *"contains a copy of `Mₙ(k)` for every `n`"* — rather than an `ω × ω` system.

As in the ℚ-model engine the units are only required to live in the image of a ring hom
`φ : R →+* S`, and **`φ` need not be injective**: the whole computation happens in `S`.

## The argument

Let `P` be a monic identity, `w` a coefficient-`1` word of maximal length `d` in its support, and
`L = w` read as a list.  Substitute for the variable `xⱼ` the sum of the superdiagonal units at
the positions where `j` occurs in `L`,

  `σ j = ∑_{k < d, L k = j} E_{k,k+1}`.

Then `E_{qq} · σ j = δ_{L q, j} E_{q,q+1}` (`diag_mul_wordSub`), and by induction
`E_{qq} · σ(v₁)⋯σ(v_m) = E_{q,q+m}` when `v` is the length-`m` segment of `L` at `q`, and `0`
otherwise (`diag_mul_wordMono`).  Hence `E₀₀ · v(σ) · E_{dd}` is `E_{0d}` for `v = w` and `0` for
every other word of length `≤ d` — the first because `w` is its own initial segment, the second
because a shorter word lands in `E_{0m}` with `m ≠ d`.  Since `P` is monic, `w` is the only
support word that survives, so `0 = ψ (P(σ)) = E_{0d} ≠ 0`.
-/

namespace P51

/-- **A ring in which every word can be separated from all no-longer words satisfies no monic
polynomial identity.**  The separating functional may be valued in an arbitrary abelian group
`A` rather than `ℚ`, and needs only `ψ w ≠ 0` rather than the normalization `ψ w = 1` — both of
which matter as soon as the ring has no `ℚ`-valued functional (positive characteristic) or no
canonical `1` to normalize against (an arbitrary base field). -/
theorem not_P_51_of_separatingFunctional {R : Type u} [Ring R] {A : Type v} [AddCommGroup A]
    (h : ∀ (n : ℕ) (w : FreeMonoid (Fin n)), ∃ (r : Fin n → R) (ψ : R →+ A),
      ψ (FreeMonoid.lift r w) ≠ 0 ∧
      ∀ v : FreeMonoid (Fin n), v.toList.length ≤ w.toList.length → v ≠ w → ψ (FreeMonoid.lift r v) = 0) :
    ¬ P_51 R := by
  rintro ⟨n, P, ⟨w, hw, hmax⟩, hid⟩
  obtain ⟨r, ψ, hone, hsep⟩ := h n w
  have h0 : ψ (evalPI r P) = 0 := by rw [hid r, map_zero]
  rw [evalPI_apply, map_finsuppSum] at h0
  simp only [map_zsmul] at h0
  have hsingle : (P.coeff.sum fun v c => c • ψ (FreeMonoid.lift r v))
      = P.coeff w • ψ (FreeMonoid.lift r w) := by
    refine Finsupp.sum_eq_single w ?_ ?_
    · intro v hv1 hv2
      rw [hsep v (hmax v (Finsupp.mem_support_iff.mpr hv1)) hv2, smul_zero]
    · intro _
      rw [zero_zsmul]
  rw [hsingle, hw, one_zsmul] at h0
  exact hone h0

end P51

namespace AbstractMatrixUnits

variable {R : Type u} [Ring R] {S : Type v} [Ring S] {n : ℕ}

/-- The matrix-unit relations `E_{ij} E_{kl} = δ_{jk} E_{il}`, required only for indices with
`i ≤ j ≤ N` and `k ≤ l ≤ N`: an **upper triangular** system of `(N+1) × (N+1)` matrix units.

The lower-triangular units are never used — the argument multiplies `E_{qq}` into superdiagonal
units and reads off `E_{0d}` — so demanding them would exclude a ring like `RING_000176`
(`T_ω(k)`), which has the diagonal and everything above it and nothing below.  The range is closed
under the products that occur: `j = k` with `i ≤ j` and `k ≤ l` gives `i ≤ l`. -/
def MulLaw (E : ℕ → ℕ → S) (N : ℕ) : Prop :=
  ∀ i j k l : ℕ, i ≤ j → j ≤ N → k ≤ l → l ≤ N → E i j * E k l = if j = k then E i l else 0

/-- The substitution for the variable `xⱼ` determined by the word `L`: the sum of the
superdiagonal matrix units `E_{k,k+1}` over the positions `k` at which `j` occurs in `L`. -/
noncomputable def wordSub (E : ℕ → ℕ → S) (L : List (Fin n)) (j : Fin n) : S :=
  ∑ k ∈ Finset.range L.length, if L[k]? = some j then E k (k + 1) else 0

/-- The monomial of the word `v` under the substitution `wordSub E L`. -/
noncomputable def wordMono (E : ℕ → ℕ → S) (L : List (Fin n)) (v : List (Fin n)) : S :=
  (v.map (wordSub E L)).prod

theorem wordMono_nil (E : ℕ → ℕ → S) (L : List (Fin n)) : wordMono E L [] = 1 := rfl

theorem wordMono_cons (E : ℕ → ℕ → S) (L : List (Fin n)) (j : Fin n) (v : List (Fin n)) :
    wordMono E L (j :: v) = wordSub E L j * wordMono E L v := rfl

/-- `E_{qq} σⱼ = E_{q,q+1}` if the `q`-th letter of `L` is `j`, and `0` otherwise. -/
theorem diag_mul_wordSub {E : ℕ → ℕ → S} {L : List (Fin n)} (hmul : MulLaw E L.length)
    (j : Fin n) {q : ℕ} (hq : q < L.length) :
    E q q * wordSub E L j = if L[q]? = some j then E q (q + 1) else 0 := by
  classical
  rw [wordSub, Finset.mul_sum]
  have hcollapse : (∑ k ∈ Finset.range L.length,
      E q q * (if L[k]? = some j then E k (k + 1) else 0))
      = E q q * (if L[q]? = some j then E q (q + 1) else 0) := by
    refine Finset.sum_eq_single q ?_ ?_
    · intro k hk hkq
      by_cases h : L[k]? = some j
      · rw [ite_eq_left h, hmul q q k (k + 1) le_rfl hq.le (Nat.le_succ k)
          (Finset.mem_range.mp hk), ite_eq_right (fun hqk => hkq hqk.symm)]
      · rw [ite_eq_right h, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hq) hmem
  rw [hcollapse]
  by_cases h : L[q]? = some j
  · rw [ite_eq_left h, hmul q q q (q + 1) le_rfl hq.le (Nat.le_succ q) hq, ite_eq_left rfl]
  · rw [ite_eq_right h, mul_zero]

/-- **The key computation.**  `E_{qq}` times the monomial of `v` is `E_{q,q+|v|}` exactly when `v`
is the length-`|v|` segment of `L` starting at position `q`, and `0` otherwise. -/
theorem diag_mul_wordMono {E : ℕ → ℕ → S} {L : List (Fin n)} (hmul : MulLaw E L.length) :
    ∀ (v : List (Fin n)) (q : ℕ), q + v.length ≤ L.length →
      E q q * wordMono E L v
        = if v = (L.drop q).take v.length then E q (q + v.length) else 0 := by
  classical
  intro v
  induction v with
  | nil => intro q _; simp [wordMono_nil]
  | cons j rest ih =>
    intro q hq
    have hqlt : q < L.length := by simp only [List.length_cons] at hq; omega
    have hrest : (q + 1) + rest.length ≤ L.length := by
      simp only [List.length_cons] at hq; omega
    have hidx : q + (j :: rest).length = (q + 1) + rest.length := by
      simp only [List.length_cons]; omega
    have hget : L[q]? = some L[q] := List.getElem?_eq_getElem hqlt
    have hseg : (L.drop q).take (j :: rest).length
        = L[q] :: (L.drop (q + 1)).take rest.length := by
      rw [List.length_cons]
      conv_lhs => rw [List.drop_eq_getElem_cons hqlt]
      rw [List.take_succ_cons]
    rw [wordMono_cons, ← mul_assoc, diag_mul_wordSub hmul j hqlt, hidx, hseg]
    by_cases hj : L[q]? = some j
    · have hjq : L[q] = j := Option.some_inj.mp (hget.symm.trans hj)
      rw [ite_eq_left hj]
      have hins : E q (q + 1) = E q (q + 1) * E (q + 1) (q + 1) := by
        rw [hmul q (q + 1) (q + 1) (q + 1) (by omega) (by omega) (by omega) (by omega),
          ite_eq_left rfl]
      rw [hins, mul_assoc, ih (q + 1) hrest]
      by_cases hr : rest = (L.drop (q + 1)).take rest.length
      · rw [ite_eq_left hr, ite_eq_left (by rw [hjq, ← hr]),
          hmul q (q + 1) (q + 1) (q + 1 + rest.length) (by omega) (by omega) (by omega)
            (by omega), ite_eq_left rfl]
      · rw [ite_eq_right hr, mul_zero, ite_eq_right]
        intro hcontra
        exact hr (List.cons.inj hcontra).2
    · rw [ite_eq_right hj, zero_mul, ite_eq_right]
      intro hcontra
      exact hj (by rw [hget, (List.cons.inj hcontra).1])

/-- **The engine.**  If for every `N` the ring `R` maps, under a ring hom `φ : R →+* S` that need
*not* be injective, onto a system of `(N+1) × (N+1)` matrix units of `S` whose superdiagonal
entries lie in the image of `φ` and with `E_{0N} ≠ 0`, then `R` satisfies no polynomial identity
(`PROP_000051`, `has_on_left = has_on_right = false`). -/
theorem not_P_51_of_matrixUnitSystems (φ : R →+* S)
    (h : ∀ N : ℕ, ∃ E : ℕ → ℕ → S, MulLaw E N ∧ (∀ k : ℕ, ∃ a : R, φ a = E k (k + 1)) ∧
      E 0 N ≠ 0) :
    ¬ P_51 R := by
  classical
  refine P51.not_P_51_of_separatingFunctional (A := S) fun n w => ?_
  set L : List (Fin n) := FreeMonoid.toList w with hL
  obtain ⟨E, hmul, hpre, hne⟩ := h L.length
  choose e he using hpre
  set r : Fin n → R :=
    fun j => ∑ k ∈ Finset.range L.length, if L[k]? = some j then e k else 0 with hr
  have hφr : ∀ j, φ (r j) = wordSub E L j := by
    intro j
    rw [hr, wordSub]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : L[k]? = some j
    · rw [ite_eq_left hk, ite_eq_left hk, he]
    · rw [ite_eq_right hk, ite_eq_right hk, map_zero]
  have key : ∀ v : FreeMonoid (Fin n),
      φ (FreeMonoid.lift r v) = wordMono E L (FreeMonoid.toList v) := by
    intro v
    rw [P51.lift_map_hom (φ : R →+* S) r v]
    simp only [hφr]
    rw [FreeMonoid.lift_apply]
    rfl
  refine ⟨r, AddMonoidHom.mk' (fun x => E 0 0 * φ x * E (L.length) (L.length))
    (fun a b => by simp [mul_add, add_mul]), ?_, ?_⟩
  · have hw0 : E 0 0 * wordMono E L L = E 0 (0 + L.length) := by
      rw [diag_mul_wordMono hmul L 0 (by omega), ite_eq_left (by simp)]
    simp only [AddMonoidHom.mk'_apply, key, ← hL, hw0, Nat.zero_add]
    rw [hmul 0 L.length L.length L.length (by omega) le_rfl le_rfl le_rfl, ite_eq_left rfl]
    exact hne
  · intro v hv hvw
    have hvl : (FreeMonoid.toList v).length ≤ L.length := hv
    simp only [AddMonoidHom.mk'_apply, key]
    rw [diag_mul_wordMono hmul (FreeMonoid.toList v) 0 (by omega)]
    by_cases hcase : FreeMonoid.toList v = (L.drop 0).take (FreeMonoid.toList v).length
    · rw [ite_eq_left hcase, Nat.zero_add]
      rcases Nat.eq_or_lt_of_le hvl with heq | hlt
      · exact absurd (FreeMonoid.ext (by
          rw [hcase, List.drop_zero, heq, List.take_length])) hvw
      · rw [hmul 0 (FreeMonoid.toList v).length L.length L.length (by omega) (by omega) le_rfl
          le_rfl, ite_eq_right (by omega)]
    · rw [ite_eq_right hcase, zero_mul]

/-- **An `ω × ω` system of matrix units in `R` itself refutes `PROP_000051`.**  The one-line
entry point: supply `E : ℕ → ℕ → R` with `E_{ij} E_{kl} = δ_{jk} E_{il}` and `E_{ij} ≠ 0`. -/
theorem not_P_51_of_matrixUnits (E : ℕ → ℕ → R)
    (hmul : ∀ i j k l : ℕ, E i j * E k l = if j = k then E i l else 0)
    (hne : ∀ i j : ℕ, E i j ≠ 0) : ¬ P_51 R :=
  not_P_51_of_matrixUnitSystems (RingHom.id R)
    fun N => ⟨E, fun i j k l _ _ _ _ => hmul i j k l, fun k => ⟨E k (k + 1), rfl⟩, hne 0 N⟩

/-- **An upper triangular system of matrix units in `R` itself refutes `PROP_000051`.**  Only the
diagonal and what is above it is needed, so this applies to `RING_000176` (`T_ω(k)`) and friends
without passing through the ambient endomorphism ring. -/
theorem not_P_51_of_upperMatrixUnits (E : ℕ → ℕ → R)
    (hmul : ∀ i j k l : ℕ, i ≤ j → k ≤ l → E i j * E k l = if j = k then E i l else 0)
    (hne : ∀ i j : ℕ, i ≤ j → E i j ≠ 0) : ¬ P_51 R :=
  not_P_51_of_matrixUnitSystems (RingHom.id R)
    fun N => ⟨E, fun i j k l hij _ hkl _ => hmul i j k l hij hkl, fun k => ⟨E k (k + 1), rfl⟩,
      hne 0 N (by omega)⟩

/-- The same, for a system living in the image of a (not necessarily injective) ring hom
`φ : R →+* S`.  Only the *superdiagonal* units have to be hit by `φ`, so the strictly-upper range
hypothesis that an upper triangular representation provides is enough. -/
theorem not_P_51_of_matrixUnits_hom (φ : R →+* S) (E : ℕ → ℕ → S)
    (hmul : ∀ i j k l : ℕ, E i j * E k l = if j = k then E i l else 0)
    (hrange : ∀ i j : ℕ, i < j → E i j ∈ Set.range φ) (hne : ∀ i j : ℕ, E i j ≠ 0) :
    ¬ P_51 R :=
  not_P_51_of_matrixUnitSystems φ
    fun N => ⟨E, fun i j k l _ _ _ _ => hmul i j k l,
      fun k => hrange k (k + 1) (Nat.lt_succ_self k), hne 0 N⟩

end AbstractMatrixUnits

namespace P51

/-! ### Rings with matrix subrings of unbounded size satisfy no polynomial identity

The engine above refutes `PROP_000051` for rings carrying a *full* `ω × ω` supply of matrix
units.  Some DART rings have no matrix units at all and yet are still not PI, because they contain
`M_N(ℚ)` as a **unital** subring for arbitrarily large `N`: the archetype is `RING_000183`,
`⟶lim M_{2^n}(ℚ)`, a simple ring with zero socle (so with no nonzero finite-rank elements
whatsoever), whose DART reason reads

> No polynomial identity works for all `M_n(ℚ)` where `n` comes from a cofinal set of `ℕ`.

The classical statement behind this is *"`M_N(F)` satisfies no polynomial identity of degree
`< 2N`"*.  Since `P_51` is stated with the monic clause, all that is needed is the much weaker
degree bound `< N`, and the witness is the same superdiagonal substitution used
above, truncated to `N` rows: for a word `L` of length `d < N`,

  `matSub N L j = ∑_{q < d, L q = j} E_{q,q+1} ∈ M_N(ℚ)`,

after which the `(0, d)` entry of the monomial of a word `v` is `1` if `v = L` and `0` for every
other word of length `≤ d` — automatically so for `|v| < d`, since a product of `|v|` superdiagonal
matrices is supported on the `|v|`-th superdiagonal.
-/

variable {n : ℕ}

/-- The substitution for the letter `j` inside `M_N(ℚ)` determined by a word `L`: the sum of the
superdiagonal matrix units `E_{q,q+1}` over the positions `q` at which `j` occurs in `L`. -/
def matSub (N : ℕ) (L : List (Fin n)) (j : Fin n) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun p q => if (q : ℕ) = (p : ℕ) + 1 ∧ L[(p : ℕ)]? = some j then 1 else 0

theorem matSub_apply (N : ℕ) (L : List (Fin n)) (j : Fin n) (p q : Fin N) :
    matSub N L j p q = if (q : ℕ) = (p : ℕ) + 1 ∧ L[(p : ℕ)]? = some j then 1 else 0 := rfl

/-- **The key computation.**  The monomial of a word `v` under the substitution `matSub N L` has
`(p, q)` entry `1` exactly when `q = p + |v|` and `v` is the length-`|v|` segment of `L` starting at
position `p`, and `0` otherwise. -/
theorem prod_matSub {N : ℕ} (L : List (Fin n)) (hN : L.length < N) :
    ∀ (v : List (Fin n)) (p q : Fin N),
      ((v.map (matSub N L)).prod) p q
        = if (q : ℕ) = (p : ℕ) + v.length ∧ v = (L.drop (p : ℕ)).take v.length then 1 else 0 := by
  intro v
  induction v with
  | nil =>
    intro p q
    simp only [List.map_nil, List.prod_nil, List.length_nil, List.take_zero, Nat.add_zero,
      Matrix.one_apply]
    by_cases h : (q : ℕ) = (p : ℕ)
    · rw [ite_eq_left (Fin.val_injective h.symm), ite_eq_left ⟨h, trivial⟩]
    · rw [ite_eq_right (fun hpq => h (congrArg Fin.val hpq.symm)), ite_eq_right (fun hc => h hc.1)]
  | cons j rest ih =>
    intro p q
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    by_cases hp : (p : ℕ) < L.length
    · have hp1 : (p : ℕ) + 1 < N := by omega
      have hget : L[(p : ℕ)]? = some L[(p : ℕ)] := List.getElem?_eq_getElem hp
      have hdrop : L.drop (p : ℕ) = L[(p : ℕ)] :: L.drop ((p : ℕ) + 1) :=
        List.drop_eq_getElem_cons hp
      by_cases hj : L[(p : ℕ)] = j
      · have hzero : ∀ m : Fin N, m ≠ (⟨(p : ℕ) + 1, hp1⟩ : Fin N) →
            matSub N L j p m * ((rest.map (matSub N L)).prod) m q = 0 := by
          intro m hm
          rw [matSub_apply, ite_eq_right, zero_mul]
          rintro ⟨h1, -⟩
          exact hm (Fin.val_injective h1)
        rw [Fintype.sum_eq_single _ hzero, matSub_apply,
          ite_eq_left ⟨rfl, by rw [hget, hj]⟩, one_mul, ih ⟨(p : ℕ) + 1, hp1⟩ q]
        have hcond : ((q : ℕ) = ((⟨(p : ℕ) + 1, hp1⟩ : Fin N) : ℕ) + rest.length ∧
              rest = (L.drop (((⟨(p : ℕ) + 1, hp1⟩ : Fin N) : ℕ))).take rest.length)
            ↔ ((q : ℕ) = (p : ℕ) + (j :: rest).length ∧
              (j :: rest) = (L.drop (p : ℕ)).take (j :: rest).length) := by
          simp only [List.length_cons, hdrop, List.take_succ_cons]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, by rw [← h2, hj]⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, (List.cons.inj h2).2⟩
        by_cases hc : (q : ℕ) = ((⟨(p : ℕ) + 1, hp1⟩ : Fin N) : ℕ) + rest.length ∧
            rest = (L.drop (((⟨(p : ℕ) + 1, hp1⟩ : Fin N) : ℕ))).take rest.length
        · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]
      · have hzero : ∀ m : Fin N, matSub N L j p m * ((rest.map (matSub N L)).prod) m q = 0 := by
          intro m
          rw [matSub_apply, ite_eq_right, zero_mul]
          rintro ⟨-, h2⟩
          exact hj (Option.some_inj.mp (hget.symm.trans h2))
        rw [Finset.sum_congr rfl fun m _ => hzero m, Finset.sum_const_zero, ite_eq_right]
        rintro ⟨-, h2⟩
        simp only [List.length_cons, hdrop, List.take_succ_cons] at h2
        exact hj (List.cons.inj h2).1.symm
    · have hget : L[(p : ℕ)]? = none := List.getElem?_eq_none (by omega)
      have hzero : ∀ m : Fin N, matSub N L j p m * ((rest.map (matSub N L)).prod) m q = 0 := by
        intro m
        rw [matSub_apply, ite_eq_right, zero_mul]
        rintro ⟨-, h2⟩
        rw [hget] at h2
        exact absurd h2.symm (Option.some_ne_none j)
      rw [Finset.sum_congr rfl fun m _ => hzero m, Finset.sum_const_zero, ite_eq_right]
      rintro ⟨-, h2⟩
      rw [List.drop_eq_nil_of_le (by omega), List.take_nil] at h2
      exact absurd h2 (List.cons_ne_nil _ _)

/-- Reading off the `(0, |L|)` entry separates the word `L` from every no-longer word. -/
theorem prod_matSub_entry {N : ℕ} (L : List (Fin n)) (hN : L.length < N)
    (v : List (Fin n)) (hv : v.length ≤ L.length) :
    ((v.map (matSub N L)).prod) ⟨0, by omega⟩ ⟨L.length, hN⟩ = if v = L then 1 else 0 := by
  rw [prod_matSub L hN v]
  by_cases hvL : v = L
  · rw [ite_eq_left hvL, ite_eq_left]
    subst hvL
    exact ⟨by simp, by simp⟩
  · rw [ite_eq_right hvL, ite_eq_right]
    rintro ⟨h1, h2⟩
    simp only [List.drop_zero] at h2
    refine hvL ?_
    have hlen : v.length = L.length := by simpa using h1.symm
    rw [h2, hlen, List.take_length]

/-- A single matrix entry, as an additive functional. -/
def entryHom (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℚ →+ ℚ where
  toFun M := M i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem entryHom_apply (N : ℕ) (i j : Fin N) (M : Matrix (Fin N) (Fin N) ℚ) :
    entryHom N i j M = M i j := rfl

/-- The evaluation-nonvanishing core of `P51.not_P_51_of_separatingFunctional`, stated so that a *fixed*
substitution (only good for words of bounded length) can be used. -/
theorem evalPI_ne_zero_of_separating {R : Type u} [Ring R] {n : ℕ}
    (P : FreeIntAlgebra n) (w : FreeMonoid (Fin n)) (hw : P.coeff w = 1)
    (hmax : ∀ v ∈ P.coeff.support, v.toList.length ≤ w.toList.length)
    (r : Fin n → R) (φ : R →+ ℚ) (hone : φ (FreeMonoid.lift r w) = 1)
    (hsep : ∀ v : FreeMonoid (Fin n), v.toList.length ≤ w.toList.length → v ≠ w →
      φ (FreeMonoid.lift r v) = 0) :
    evalPI r P ≠ 0 := by
  intro h0
  have h : φ (evalPI r P) = 0 := by rw [h0, map_zero]
  rw [evalPI_apply, map_finsuppSum] at h
  simp only [map_zsmul] at h
  have hsingle : (P.coeff.sum fun v c => c • φ (FreeMonoid.lift r v))
      = P.coeff w • φ (FreeMonoid.lift r w) := by
    refine Finsupp.sum_eq_single w ?_ ?_
    · intro v hv1 hv2
      rw [hsep v (hmax v (Finsupp.mem_support_iff.mpr hv1)) hv2, smul_zero]
    · intro _
      rw [zero_zsmul]
  rw [hsingle, hone, hw, one_zsmul] at h
  exact one_ne_zero h

/-- **A monic identity of degree `d` fails in `M_N(ℚ)` as soon as `d < N`.** -/
theorem evalPI_matSub_ne_zero {N : ℕ} (w : FreeMonoid (Fin n)) (hN : w.toList.length < N)
    (P : FreeIntAlgebra n) (hw : P.coeff w = 1)
    (hmax : ∀ v ∈ P.coeff.support, v.toList.length ≤ w.toList.length) :
    evalPI (matSub N (FreeMonoid.toList w)) P ≠ 0 := by
  have hN' : (FreeMonoid.toList w).length < N := hN
  refine evalPI_ne_zero_of_separating P w hw hmax (matSub N (FreeMonoid.toList w))
    (entryHom N ⟨0, by omega⟩ ⟨(FreeMonoid.toList w).length, hN'⟩) ?_ ?_
  · rw [entryHom_apply, FreeMonoid.lift_apply, prod_matSub_entry _ hN' _ le_rfl, ite_eq_left rfl]
  · intro v hv hne
    rw [entryHom_apply, FreeMonoid.lift_apply, prod_matSub_entry _ hN' _ hv,
      ite_eq_right (fun h => hne (FreeMonoid.ext h))]

/-- **A ring containing `M_N(ℚ)` as a unital subring for arbitrarily large `N` satisfies no
polynomial identity** (`PROP_000051`, `has_on_left = has_on_right = false`). -/
theorem not_P_51_of_bigMatrixSubrings {R : Type u} [Ring R]
    (h : ∀ N : ℕ, ∃ M : ℕ, N < M ∧ ∃ f : Matrix (Fin M) (Fin M) ℚ →+* R, Function.Injective f) :
    ¬ P_51 R := by
  rintro ⟨n, P, ⟨w, hw, hmax⟩, hid⟩
  obtain ⟨M, hM, f, hf⟩ := h w.toList.length
  refine evalPI_matSub_ne_zero w hM P hw hmax ?_
  apply hf
  rw [evalPI_map f, map_zero]
  exact hid _

end P51

end DartLean
