module

public import DartLean.Slop.Rings.R_124.UCData
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Rings.R_124.Monomial
public import DartLean.Slop.Excellence.DenseSingularLocus
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Rings.R_124.Characters
public import DartLean.Slop.MonoidAlgebra.OrderedGroupAlgebraJacobson
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Regular.StableRangeRefutations

@[expose] public section

/-! # `R_124`: ring-property facts

Proofs of `P_m` facts about `R_124` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000124` is **commutative** (`PROP_000001`): it is a semigroup algebra over a
commutative monoid. -/
@[dart_ring_property]
theorem P_1_R_124 : P_1 R_124 := by
  dsimp [P_1, R_124]
  infer_instance

end

section

/-! ### `RING_000124` does not have stable range one (`PROP_000027`, **lacks**)

Units of `F₂[Γ]` are trivial: `Γ` embeds in the lexicographically ordered group `ℚ ×ₗ ℚ`, and in
a linearly ordered abelian group algebra over a domain every unit is a monomial
(`OrderedGroupAlgebra.exists_single_of_isUnit`); a monomial `t^s` with inverse `t^{s'}` has
`s + s' = 0` in `Γ`, so `s = 0`.

With `y = t^(1,1)` we have `y·y + (1 + y²) = 1`, but `y + r(1 + y²)` is never a unit: if it were,
it would be `1`, so `r(1+y)² = 1 + y`, hence `r(1+y) = 1` and `1 + y` is a unit, yet it is not a
monomial. -/

namespace R_124

/-- `Γ ↪ ℚ ×ₗ ℚ`. -/
def lexHom : CohnMonoid →+ Lex (Fin 2 → ℚ) where
  toFun s := toLex ![(s : ℚ × ℚ).1, (s : ℚ × ℚ).2]
  map_zero' := by
    apply ofLex.injective
    funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    apply ofLex.injective
    funext i; fin_cases i <;> rfl

theorem lexHom_injective : Function.Injective lexHom :=
  fun x y h => by
    have h' := toLex.injective (show toLex ![(x : ℚ × ℚ).1, (x : ℚ × ℚ).2]
      = toLex ![(y : ℚ × ℚ).1, (y : ℚ × ℚ).2] from h)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simpa using congrFun h' 0
    · simpa using congrFun h' 1

/-- `F₂[Γ] → F₂[ℚ ×ₗ ℚ]`. -/
noncomputable def psi : R_124 →+* AddMonoidAlgebra (ZMod 2) (Lex (Fin 2 → ℚ)) :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) lexHom

theorem coeff_psi (u : R_124) (s : CohnMonoid) : (psi u).coeff (lexHom s) = u.coeff s := by
  change (Finsupp.mapDomain lexHom u.coeff) (lexHom s) = _
  exact Finsupp.mapDomain_apply_of_injective lexHom_injective _ _

/-- **Units of `F₂[Γ]` are monomials.** -/
theorem exists_single_of_isUnit {u : R_124} (hu : IsUnit u) :
    ∃ (s : CohnMonoid) (c : ZMod 2), u = AddMonoidAlgebra.single s c := by
  obtain ⟨g, c, -, hg⟩ := OrderedGroupAlgebra.exists_single_of_isUnit (hu.map psi)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero hu
  obtain ⟨s, hs⟩ : ∃ s, u.coeff s ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (AddMonoidAlgebra.ext (Finsupp.ext h))
  refine ⟨s, u.coeff s, AddMonoidAlgebra.ext (Finsupp.ext fun s' => ?_)⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : s = s'
  · subst h; simp
  · simp only [Ne.symm h, ite_false]
    by_contra hne
    have h1 := coeff_psi u s'
    have h2 := coeff_psi u s
    rw [hg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h1 h2
    by_cases e1 : g = lexHom s'
    · by_cases e2 : g = lexHom s
      · exact h (lexHom_injective (e2.symm.trans e1))
      · simp only [Ne.symm e2, ite_false] at h2; exact hs h2.symm
    · simp only [Ne.symm e1, ite_false] at h1; exact hne h1.symm

theorem one_eq_single : (1 : R_124) = AddMonoidAlgebra.single 0 1 := AddMonoidAlgebra.one_def

/-- A unit of `F₂[Γ]` is `1`. -/
theorem eq_one_of_isUnit {u : R_124} (hu : IsUnit u) : u = 1 := by
  obtain ⟨s, c, rfl⟩ := exists_single_of_isUnit hu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hwu : IsUnit w := IsUnit.of_mul_eq_one (AddMonoidAlgebra.single s c) (by rw [mul_comm]; exact hw)
  obtain ⟨s', c', rfl⟩ := exists_single_of_isUnit hwu
  rw [AddMonoidAlgebra.single_mul_single, one_eq_single] at hw
  have hs : s + s' = 0 := by
    by_contra hne
    have h := congrArg (fun x : R_124 => x.coeff 0) hw
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
    simp [Ne.symm hne] at h
  have hs0 : s = 0 := by
    have := (coe_add_eq_zero_iff s s').mp (by rw [hs]; rfl)
    exact Subtype.ext this.1
  have hcc : c * c' = 1 := by
    have h := congrArg (fun x : R_124 => x.coeff 0) hw
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hs, ite_true] at h
    exact h
  have hc : c = 1 := by
    have key : ∀ a b : ZMod 2, a * b = 1 → a = 1 := by decide
    exact key c c' hcc
  rw [hs0, hc, ← one_eq_single]

theorem one_add_a_ne_one : (1 + a : R_124) ≠ 1 := by
  intro h
  have h2 : a = 0 := by simpa using h
  have := congrArg (fun x : R_124 => x.coeff oneOne) h2
  simp [a, AddMonoidAlgebra.coeff_single] at this

theorem not_isUnit_one_add_a : ¬ IsUnit (1 + a : R_124) :=
  fun h => one_add_a_ne_one (eq_one_of_isUnit h)

end R_124

open R_124 in
/-- `RING_000124` does not have stable range one (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_124 : ¬ P_27 R_124 := by
  have hy2 : a * a + (1 + a ^ 2) = 1 := by
    have h2 : (2 : R_124) * a ^ 2 = 0 := by rw [DartLean.R_124.Core.two_eq_zero, zero_mul]
    linear_combination h2
  refine StableRangeRefute.not_isStableRange1_of_witness a (1 + a ^ 2) a hy2 ?_
  intro r hr
  have hu := eq_one_of_isUnit hr
  have h1 : (1 + a) * (r * (1 + a)) = (1 + a) * 1 := by
    have h2 : (2 : R_124) * a = 0 := by rw [DartLean.R_124.Core.two_eq_zero, zero_mul]
    linear_combination hu + (r - 1) * h2
  have hne : (1 + a : R_124) ≠ 0 := by
    intro h
    have := congrArg (fun x : R_124 => x.coeff 0) h
    have h0 : (0 : CohnMonoid) ≠ oneOne := fun h' => by
      have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).1) h'
      simp [oneOne] at this
    rw [one_eq_single, a, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, add_apply, Finsupp.single_apply,
      Finsupp.single_apply] at this
    simp [h0] at this
  have h4 := mul_left_cancel₀ hne (by simpa using h1 : (1 + a) * (r * (1 + a)) = (1 + a) * 1)
  exact not_isUnit_one_add_a (IsUnit.of_mul_eq_one r (by rw [mul_comm]; exact h4))

end

section

/-! ### `RING_000124` (Cohn's `F₂[Γ]`) is universally catenary (`PROP_000132`)

Every finitely generated `R_124`-algebra is a quotient of some `R_124[Z₁, …, Z_n]`, and each
`R_124[Z₁, …, Z_n]` is catenary (`R_124.isCatenaryOrder_mvPolynomial`): the transcendence degree
of `R' ⧸ P` over `F₂` drops by exactly one across every cover of primes
(`R_124.Data.isCatenaryOrder`). Away from `u = X^{(1,1)}` this is the König gluing
of minimal primes along the affine tower `F₂[ℚ≥0²] = ⋃_N F₂[x^{1/(N+1)!}, y^{1/(N+1)!}]`; above `u`
it is the dimension step in `F₂[Z]`; across the boundary it combines both with a generic-fibre
prime. This is done in transcendence-degree form, which removes the need for Jarboui–Jerbi's pullback criterion. -/

/-- **`RING_000124` is universally catenary.** -/
theorem R_124.isUniversallyCatenaryRing : IsUniversallyCatenaryRing R_124 := by
  intro A _ _ hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have hquot : IsCatenaryOrder (PrimeSpectrum (MvPolynomial (Fin n) R_124 ⧸ RingHom.ker f.toRingHom)) :=
    isCatenaryOrder_quotient _ (R_124.isCatenaryOrder_mvPolynomial n)
  exact IsCatenaryOrder.of_orderIso
    (PrimeSpectrum.comapEquiv (Ideal.quotientKerAlgEquivOfSurjective hf).toRingEquiv) hquot

/-- **`RING_000124` is universally catenary** (`PROP_000132`). -/
@[dart_ring_property]
theorem P_132_R_124 : P_132 R_124 :=
  ⟨⟨⟨mul_comm⟩⟩, R_124.isUniversallyCatenaryRing⟩

end

section

open AddMonoidAlgebra IsLocalRing

/-! ### `RING_000124` (Cohn's `F₂[Γ]`) is not J-0 (`PROP_000142`)

`R` is perfect (`R_124.Core.sqrtHom_mul_self`), so for a
nonzero prime `P` the local ring `R_P` has `𝔪 = 𝔪²`; if it were regular (hence Noetherian),
`𝔪` would be a finitely generated idempotent ideal of a domain, hence `0`, forcing `P = 0`.
Every nonempty `D(f)` contains a nonzero prime: `P = ker(X^{(a,b)} ↦ t^{a + l b})` for a
positive integer `l` making `s ↦ s₁ + l s₂` injective on the support of `f` (all but finitely
many `l` work); `P` contains `X^{(1+l,1)} - X^{(1,2)}`. -/

namespace R_124.Core

/-- **In a domain where every element is a square, `A_P` is not regular for `P ≠ 0`.** -/
theorem not_isRegularLocalRing_of_forall_square {A : Type*} [CommRing A] [IsDomain A]
    (hsq : ∀ a : A, ∃ b, b * b = a) (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    ¬ IsRegularLocalRing (Localization.AtPrime P) := by
  intro hreg
  set L := Localization.AtPrime P
  have hm : IsIdempotentElem (maximalIdeal L) := by
    refine le_antisymm Ideal.mul_le_right fun x hx => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    obtain ⟨b, rfl⟩ := hsq a
    obtain ⟨t, ht⟩ := hsq (s : A)
    have htP : t ∈ P.primeCompl := fun h => s.property (ht ▸ P.mul_mem_left t h)
    have hy : IsLocalization.mk' L (b * b) s =
        IsLocalization.mk' L b ⟨t, htP⟩ * IsLocalization.mk' L b ⟨t, htP⟩ := by
      rw [← IsLocalization.mk'_mul]
      congr 1
      exact Subtype.ext ht.symm
    change IsLocalization.mk' L (b * b) s ∈ maximalIdeal L at hx
    change IsLocalization.mk' L (b * b) s ∈ maximalIdeal L * maximalIdeal L
    rw [hy] at hx ⊢
    have hyM := (maximalIdeal.isMaximal L).isPrime.mem_or_mem hx
    have hyM' : IsLocalization.mk' L b ⟨t, htP⟩ ∈ maximalIdeal L := hyM.elim id id
    exact Ideal.mul_mem_mul hyM' hyM'
  have hfg : (maximalIdeal L).FG := IsNoetherian.noetherian _
  rcases (Ideal.isIdempotentElem_iff_eq_bot_or_top _ hfg).mp hm with h | h
  · obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have hmem : algebraMap A L x ∈ maximalIdeal L := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hxP
    rw [h, Ideal.mem_bot] at hmem
    exact hx0 (IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
      (hmem.trans (map_zero _).symm))
  · exact (maximalIdeal.isMaximal L).ne_top h

/-- For `f ≠ 0`, some positive integer `l` makes `wt l` injective on the support of `f`. -/
theorem exists_injOn_wt (F : Finset CohnMonoid) :
    ∃ n : ℕ, Set.InjOn (wt ((n : ℚ) + 1)) (F : Set CohnMonoid) := by
  classical
  set B : Set ℕ := ⋃ s ∈ F, ⋃ t ∈ F,
    {n : ℕ | s ≠ t ∧ wt ((n : ℚ) + 1) s = wt ((n : ℚ) + 1) t}
  have hB : B.Finite := by
    refine Set.Finite.biUnion F.finite_toSet fun s _ => Set.Finite.biUnion F.finite_toSet
      fun t _ => Set.Subsingleton.finite ?_
    rintro n ⟨hst, hn⟩ m ⟨-, hm⟩
    simp only [wt_apply] at hn hm
    by_contra hnm
    have hnm' : ((n : ℚ) + 1) - ((m : ℚ) + 1) ≠ 0 := fun h =>
      hnm (by exact_mod_cast (by linarith : (n : ℚ) = m))
    have h2 : (s : ℚ × ℚ).2 = (t : ℚ × ℚ).2 := by
      have : (((n : ℚ) + 1) - ((m : ℚ) + 1)) * ((s : ℚ × ℚ).2 - (t : ℚ × ℚ).2) = 0 := by
        linear_combination hn - hm
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hnm'
      · exact sub_eq_zero.mp h
    have h1 : (s : ℚ × ℚ).1 = (t : ℚ × ℚ).1 := by
      rw [h2] at hn; linarith
    exact hst (Subtype.ext (Prod.ext h1 h2))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset hB.toFinset
  refine ⟨n, fun s hs t ht hst => ?_⟩
  by_contra hne
  exact hn (hB.mem_toFinset.mpr (Set.mem_biUnion hs (Set.mem_biUnion ht ⟨hne, hst⟩)))

/-- **Every nonzero `f` avoids a nonzero prime.** -/
theorem exists_prime_ne_bot_notMem {f : R_124} (hf : f ≠ 0) :
    ∃ P : Ideal R_124, P.IsPrime ∧ P ≠ ⊥ ∧ f ∉ P := by
  classical
  obtain ⟨n, hinj⟩ := exists_injOn_wt (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support
  set l : ℚ := (n : ℚ) + 1
  have hl : 0 < l := by positivity
  refine ⟨RingHom.ker (phiW l), RingHom.ker_isPrime _, ?_, ?_⟩
  · intro h
    have hmem : mono (pt (1 + l) 1 (by linarith) one_pos) - mono (pt 1 2 one_pos two_pos) ∈
        RingHom.ker (phiW l) := by
      rw [RingHom.mem_ker, map_sub, phiW_mono, phiW_mono, sub_eq_zero]
      congr 1
      simp only [wt_apply, coe_pt]
      ring
    rw [h, Ideal.mem_bot, sub_eq_zero] at hmem
    have := congrArg (fun x : R_124 =>
      (x : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff (pt (1 + l) 1 (by linarith) one_pos)) hmem
    have hne : pt (1 + l) 1 (by linarith) one_pos ≠ pt 1 2 one_pos two_pos := by
      intro h
      have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).2) h
      norm_num at this
    simp [mono, coeff_single, hne.symm] at this
  · intro h
    have hsupp : (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hf (AddMonoidAlgebra.coeff_injective (by simpa using h0))
    obtain ⟨s, hs⟩ := hsupp
    have hc := coeff_phiW_of_injOn l f hinj s hs
    rw [RingHom.mem_ker.mp h] at hc
    exact (Finsupp.mem_support_iff.mp hs) (by simpa using hc.symm)

end R_124.Core

/-- **`RING_000124` is not J-0** (`PROP_000142`). -/
@[dart_ring_property]
theorem not_P_142_R_124 : ¬ P_142 R_124 :=
  not_P_142_of_dense_singular R_124 fun f hf => by
    obtain ⟨P, hP, hP0, hfP⟩ := R_124.Core.exists_prime_ne_bot_notMem hf
    exact ⟨⟨P, hP⟩, hfP, R_124.Core.not_isRegularLocalRing_of_forall_square
      (fun a => ⟨R_124.Core.sqrtHom a, R_124.Core.sqrtHom_mul_self a⟩) P hP0⟩

end

section

/-- Cohn's monoid `Γ ⊆ ℚ × ℚ` is countable. -/
instance : Countable CohnMonoid :=
  inferInstanceAs (Countable {p : ℚ × ℚ // p ∈ CohnMonoid})

/-- `RING_000124` (`F₂[Γ]`) is countable (`PROP_000149`): it is `Γ →₀ 𝔽₂`, a `Finsupp` over
countable data. -/
@[dart_ring_property]
theorem P_149_R_124 : P_149 R_124 := by
  dsimp [P_149]
  exact Countable.of_equiv _ (AddMonoidAlgebra.coeffEquiv (R := ZMod 2) (M := CohnMonoid)).symm

end

section

/-! ### `RING_000124` is not `h`-local (`PROP_000166`, **lacks**)

`φ : F₂[Γ] → F₂[ℚ]`, induced by `(a, b) ↦ a + b`, has prime kernel `P ≠ 0` (it contains
`t^(1,2) - t^(2,1)`).  Both maximal ideals `ker evOrigin` and `ker evOne` contain `P`, and they are
distinct (`t^(1,1)` separates them), so `P` violates the "unique maximal ideal" clause. -/

namespace R_124

/-- `(a, b) ↦ a + b` on `Γ`. -/
def sumHom : CohnMonoid →+ ℚ :=
  (AddMonoidHom.fst ℚ ℚ + AddMonoidHom.snd ℚ ℚ).comp CohnMonoid.subtype

theorem sumHom_apply (s : CohnMonoid) : sumHom s = (s : ℚ × ℚ).1 + (s : ℚ × ℚ).2 := rfl

theorem sumHom_eq_zero_iff (s : CohnMonoid) : sumHom s = 0 ↔ (s : ℚ × ℚ) = 0 := by
  obtain ⟨⟨p, q⟩, hs⟩ := s
  rw [mem_CohnMonoid] at hs
  change p + q = 0 ↔ (p, q) = 0
  rw [Prod.mk_eq_zero]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : p = 0 := h1
    have h2' : q = 0 := h2
    simp [h1', h2']
  · constructor <;> intro h <;> exfalso <;> linarith

/-- `F₂[Γ] → F₂[ℚ]`, pushing forward along `(a, b) ↦ a + b`. -/
noncomputable def phi : R_124 →+* AddMonoidAlgebra (ZMod 2) ℚ :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) sumHom

theorem phi_single (s : CohnMonoid) (c : ZMod 2) :
    phi (AddMonoidAlgebra.single s c) = AddMonoidAlgebra.single (sumHom s) c := by
  change AddMonoidAlgebra.mapDomain sumHom (AddMonoidAlgebra.single s c) = _
  exact AddMonoidAlgebra.mapDomain_single

/-- The augmentation `F₂[ℚ] → 𝔽₂`. -/
noncomputable def augQ : AddMonoidAlgebra (ZMod 2) ℚ →+* ZMod 2 :=
  (AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) ℚ 1).toRingHom

theorem evOne_eq_augQ_phi : evOne = augQ.comp phi := by
  apply AddMonoidAlgebra.ringHom_ext'
  · ext c; simp [evOne, augQ, phi]
  · refine MonoidHom.ext fun s => ?_
    simp [evOne, augQ, phi, AddMonoidAlgebra.of_apply]

theorem evOrigin_eq_coeff (f : R_124) : evOrigin f = (phi f).coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c =>
    have h1 : evOrigin (AddMonoidAlgebra.single s c) = c * chiOrigin (Multiplicative.ofAdd s) := by
      change AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid chiOrigin
        (AddMonoidAlgebra.single s c) = _
      rw [AddMonoidAlgebra.lift_single]; rfl
    rw [h1, phi_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [chiOrigin, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ← sumHom_eq_zero_iff]
    by_cases h : sumHom s = 0
    · simp [h]
    · simp [h, Ne.symm h]

end R_124

open R_124 in
/-- `RING_000124` is not `h`-local (`PROP_000166`). -/
@[dart_ring_property]
theorem not_P_166_R_124 : ¬ P_166 R_124 := by
  rintro ⟨_, -, -, hh⟩
  have hP : (RingHom.ker phi).IsPrime := RingHom.ker_isPrime phi
  have hne : RingHom.ker phi ≠ ⊥ := by
    let s₁ : CohnMonoid := ⟨((1 : ℚ), (2 : ℚ)), one_two_mem_CohnMonoid⟩
    let s₂ : CohnMonoid := ⟨((2 : ℚ), (1 : ℚ)), two_one_mem_CohnMonoid⟩
    have hs : sumHom s₁ = sumHom s₂ := by
      simp only [sumHom_apply, s₁, s₂]; norm_num
    have hmem : (AddMonoidAlgebra.single s₁ 1 - AddMonoidAlgebra.single s₂ 1 : R_124) ∈
        RingHom.ker phi := by
      rw [RingHom.mem_ker, map_sub, phi_single, phi_single, hs, sub_self]
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem
    have h12 : s₁ ≠ s₂ := by
      intro h
      have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).1) h
      simp [s₁, s₂] at this
    have h := congrArg AddMonoidAlgebra.coeff (sub_eq_zero.mp hmem)
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single] at h
    exact h12 ((Finsupp.single_left_inj (one_ne_zero)).mp h)
  have hm0 : (RingHom.ker evOrigin).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have hm1 : (RingHom.ker evOne).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have hle0 : RingHom.ker phi ≤ RingHom.ker evOrigin := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [evOrigin_eq_coeff, hx]; rfl
  have hle1 : RingHom.ker phi ≤ RingHom.ker evOne := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [evOne_eq_augQ_phi]
    change augQ (phi x) = 0
    rw [hx, map_zero]
  obtain ⟨m, -, hu⟩ := hh _ hP hne
  have e0 := hu _ ⟨hm0, hle0⟩
  have e1 := hu _ ⟨hm1, hle1⟩
  have : a ∈ RingHom.ker evOrigin := by rw [RingHom.mem_ker]; exact evOrigin_a
  rw [e0, ← e1, RingHom.mem_ker, evOne_a] at this
  exact one_ne_zero this

end

end DartLean
