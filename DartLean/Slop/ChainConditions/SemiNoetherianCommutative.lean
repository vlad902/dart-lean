module

public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.Distributive.ArithmeticalCriterion

@[expose] public section

universe u

namespace DartLean

/-! # Semi-Noetherianity of commutative rings via `𝔪 N ≠ N`

For a commutative ring, a nonzero ideal `N` has a maximal subideal as soon as `𝔪 N ≠ N` for one
maximal ideal `𝔪` (`P176_global_aux`), and conversely a maximal subideal `M < N` forces
`𝔪 N ≤ M` for the maximal ideal `𝔪 = (M : N)`.  This file packages both directions into the
three statements:

* `P_176_of_finite_maximal_of_separated` — a commutative ring with finitely many maximal ideals
  and `⋂ₙ Jⁿ = 0` is semi-Noetherian (T_100361's general form);
* `P_176_of_isDomain_of_localization` — a domain is semi-Noetherian as soon as its localization
  at *one* maximal ideal is (T_100362's general form);
* `not_P_176_of_arithCriterion` — a commutative arithmetical ring with a nonzero, non-maximal
  prime `P` contained in every maximal ideal is not semi-Noetherian (T_100360's general form).
-/

/-- **Commutative criterion.**  If every nonzero ideal `N` has a maximal ideal `𝔪` with
`𝔪 N ≠ N`, the commutative ring is semi-Noetherian. -/
theorem P_176_of_forall_exists_maximal_mul_ne {R : Type u} [CommRing R]
    (h : ∀ N : Ideal R, N ≠ ⊥ → ∃ m : Ideal R, m.IsMaximal ∧ m * N ≠ N) : P_176.left R := by
  intro N hN
  obtain ⟨m, hm, hmN⟩ := h N hN
  exact P176_global_aux m N hmN

/-- **Semilocal and `J`-adically separated ⟹ semi-Noetherian** (commutative).  If `R` has finitely
many maximal ideals and `⋂ₙ J(R)ⁿ = 0`, then `R` is semi-Noetherian.

If `𝔪 N = N` for every maximal `𝔪`, then `I N = N` for the (finite) product `I` of the maximal
ideals, and `I ≤ J`; hence `N = Iⁿ N ≤ Jⁿ` for all `n`, so `N = 0`.  (Shock 1974, Prop. 2.2
(3) ⟹ (1), in its commutative semilocal special case.) -/
theorem P_176_of_finite_maximal_of_separated {R : Type u} [CommRing R]
    (hfin : {m : Ideal R | m.IsMaximal}.Finite)
    (hsep : ∀ x : R, (∀ n : ℕ, x ∈ Ring.jacobson R ^ n) → x = 0) : P_176.left R := by
  classical
  refine P_176_of_forall_exists_maximal_mul_ne fun N hN => ?_
  by_contra hall
  push Not at hall
  set I : Ideal R := ∏ m ∈ hfin.toFinset, m with hI
  have hIN : I * N = N := by
    refine Finset.prod_induction (fun m => m) (fun K : Ideal R => K * N = N) ?_ ?_ ?_
    · intro a b ha hb
      rw [mul_assoc, hb, ha]
    · exact one_mul N
    · intro m hm
      exact hall m (hfin.mem_toFinset.mp hm)
  have hIJ : I ≤ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf fun m hm => ?_
    exact (Ideal.prod_le_inf).trans (Finset.inf_le (hfin.mem_toFinset.mpr hm))
  have hpow : ∀ n : ℕ, N ≤ Ring.jacobson R ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← hIN]
      exact Ideal.mul_mono hIJ ih
  exact hN (eq_bot_iff.mpr fun x hx => (Ideal.mem_bot).mpr (hsep x fun n => hpow n hx))

/-- **A domain is semi-Noetherian once one localization at a maximal ideal is.**  For `0 ≠ N`,
`N R_𝔪 ≠ 0` (the localization map of a domain is injective), so `𝔪 N R_𝔪 ≠ N R_𝔪`
(`P176_local_aux`), hence `𝔪 N ≠ N` and `P176_global_aux` applies. -/
theorem P_176_of_isDomain_of_localization {R : Type u} [CommRing R] [IsDomain R]
    (m : Ideal R) [hm : m.IsMaximal] (h : P_176.left (Localization.AtPrime m)) :
    P_176.left R := by
  have := hm.isPrime
  refine P_176_of_forall_exists_maximal_mul_ne fun N hN => ⟨m, hm, fun hmN => ?_⟩
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime m)) :=
    IsLocalization.injective _ m.primeCompl_le_nonZeroDivisors
  obtain ⟨M, hMN, hne, hmax⟩ := h (N.map (algebraMap R (Localization.AtPrime m))) (by
    intro hbot
    have hmem := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime m)) hxN
    rw [hbot, Ideal.mem_bot] at hmem
    exact hx0 (hinj (by rw [hmem, map_zero])))
  refine P176_local_aux hMN hne hmax ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m, ← Ideal.map_mul, hmN]

/-- In a commutative ring, if `P = M ⊔ (x)` then the ideal `(M : P)` of elements carrying `P`
into `M` contains every `y` with `y x ∈ M`. -/
theorem mem_colon_of_mul_mem {R : Type u} [CommRing R] {M P : Ideal R} {x y : R}
    (hP : M ⊔ Ideal.span {x} = P) (hy : y * x ∈ M) : ∀ p ∈ P, y * p ∈ M := by
  intro p hp
  rw [← hP] at hp
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  rw [mul_add, show y * (c * x) = c * (y * x) by ring]
  exact M.add_mem (M.mul_mem_left _ ha) (M.mul_mem_left _ hy)

/-- **A maximal subideal is cut out by a maximal ideal.**  If `M` is a maximal subideal of `P` in
a commutative ring, the ideal `{r | r P ⊆ M}` is maximal (`P / M` is simple). -/
theorem isMaximal_colon_of_maximal_subideal {R : Type u} [CommRing R] {M P : Ideal R}
    (hMP : M ≤ P) (hne : M ≠ P) (hmax : ∀ M' : Ideal R, M ≤ M' → M' ≤ P → M' = M ∨ M' = P) :
    ∃ C : Ideal R, C.IsMaximal ∧ (∀ r ∈ C, ∀ p ∈ P, r * p ∈ M) := by
  obtain ⟨x, hxP, hxM⟩ : ∃ x ∈ P, x ∉ M := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hMP h)
  -- `M ⊔ (z) = P` for every `z ∈ P ∖ M`.
  have hgen : ∀ z ∈ P, z ∉ M → M ⊔ Ideal.span {z} = P := by
    intro z hzP hzM
    rcases hmax (M ⊔ Ideal.span {z}) le_sup_left
      (sup_le hMP ((Ideal.span_singleton_le_iff_mem _).mpr hzP)) with h | h
    · exact absurd (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)) hzM
    · exact h
  have hPx := hgen x hxP hxM
  let C : Ideal R :=
    { carrier := {r | ∀ p ∈ P, r * p ∈ M}
      add_mem' := fun {a b} ha hb p hp => by rw [add_mul]; exact M.add_mem (ha p hp) (hb p hp)
      zero_mem' := fun p _ => by rw [zero_mul]; exact M.zero_mem
      smul_mem' := fun c a ha p hp => by
        rw [smul_eq_mul, mul_assoc]; exact M.mul_mem_left _ (ha p hp) }
  refine ⟨C, Ideal.isMaximal_iff.mpr ⟨fun h1 => hxM (by simpa using h1 x hxP), ?_⟩, fun r hr => hr⟩
  intro K r hCK hrC hrK
  -- `r x ∉ M`, so `M ⊔ (r x) = P`, so `x = m + c r x`, so `1 - c r ∈ C ⊆ K`.
  have hrx : r * x ∉ M := fun h => hrC (mem_colon_of_mul_mem hPx h)
  have hrxP : r * x ∈ P := P.mul_mem_left _ hxP
  have hx : x ∈ M ⊔ Ideal.span {r * x} := (hgen _ hrxP hrx).symm ▸ hxP
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have h1 : (1 - c * r) * x ∈ M := by
    have : (1 - c * r) * x = a := by linear_combination (-1 : R) * hab
    rw [this]; exact ha
  have hC : (1 - c * r) ∈ K := hCK (mem_colon_of_mul_mem hPx h1)
  have : (1 : R) = (1 - c * r) + c * r := by ring
  rw [this]
  exact K.add_mem hC (K.mul_mem_left _ hrK)

/-- **Arithmetical rings with a nonzero non-maximal prime inside the Jacobson radical are not
semi-Noetherian** (commutative).  Let `R` satisfy the elementwise arithmetical criterion and let
`P` be a nonzero prime contained in every maximal ideal that is not itself maximal.  Then `P` has
no maximal subideal.

Suppose `M < P` is maximal; take `x ∈ P ∖ M` and the maximal ideal `C = (M : P)`.  As `P ≤ C`
and `P` is not maximal, pick `a ∈ C ∖ P`.  The criterion gives `s + t = 1`, `s a = u x`,
`t x = v a`.  From `s a ∈ P`, `a ∉ P`: `s ∈ P ⊆ J`, so `t = 1 - s` is a unit and `x = t⁻¹ v a`;
`x ∈ P`, `a ∉ P` give `t⁻¹ v ∈ P`, so `x ∈ C P ⊆ M` — a contradiction.  (This is the elementwise
form of "`P_𝔪 = a P_𝔪` in the chain ring `R_𝔪`".) -/
theorem not_P_176_of_arithCriterion {R : Type u} [CommRing R] (harith : ArithCriterion R)
    (P : Ideal R) [hP : P.IsPrime] (hP0 : P ≠ ⊥) (hPJ : ∀ m : Ideal R, m.IsMaximal → P ≤ m)
    (hPmax : ¬ P.IsMaximal) : ¬ P_176.left R := by
  intro h
  obtain ⟨M, hMP, hne, hmax⟩ := h P hP0
  obtain ⟨C, hC, hCM⟩ := isMaximal_colon_of_maximal_subideal hMP hne hmax
  obtain ⟨x, hxP, hxM⟩ : ∃ x ∈ P, x ∉ M := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hMP h)
  obtain ⟨a, haC, haP⟩ : ∃ a ∈ C, a ∉ P := by
    by_contra h
    push Not at h
    exact hPmax ((le_antisymm (hPJ C hC) h) ▸ hC)
  obtain ⟨s, t, u, v, hst, hsa, htx⟩ := harith x a
  have hs : s ∈ P := by
    have : s * a ∈ P := hsa ▸ P.mul_mem_left u hxP
    exact (hP.mem_or_mem this).resolve_right haP
  have ht : IsUnit t := by
    by_contra hnu
    obtain ⟨m, hm, htm⟩ := exists_max_ideal_of_mem_nonunits hnu
    have : (1 : R) ∈ m := hst ▸ m.add_mem (hPJ m hm hs) htm
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr this)
  obtain ⟨w, hw⟩ := ht.exists_left_inv
  have hx : x = a * (w * v) := by
    calc x = w * (t * x) := by rw [← mul_assoc, hw, one_mul]
      _ = a * (w * v) := by rw [htx]; ring
  have hwv : w * v ∈ P := by
    have : a * (w * v) ∈ P := hx ▸ hxP
    exact (hP.mem_or_mem this).resolve_left haP
  exact hxM (hx ▸ hCM a haC _ hwv)

end DartLean
