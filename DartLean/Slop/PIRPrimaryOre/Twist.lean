module

public import DartLean.Slop.NCAdicCompletion.PrincipalReduction
public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.Localization.OreStructureTheorems

@[expose] public section

/-! # Nilpotent-radical tools for primary left PIRs

Let `R` be a left principal ideal ring and `P` a nilpotent two-sided ideal with `R ⧸ P` prime
(A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123 (1970), II.5.1 and Johnson's third
theorem II.4.6).

* `le_span_and_mul_eq_zero` (**5.1**): if `d̄` is regular in `R ⧸ P`, then `P ⊆ R d` and
  `ℓ(d) = 0`.
* `mem_of_forall_mul_eq_zero_of_ne_bot`: the right annihilator of a nonzero two-sided ideal lies
  in `P`.  (It is a two-sided principal ideal `R f`; `f` nilpotent puts it in `P` by primeness,
  and otherwise Johnson's third theorem makes `f` left regular.)
* Module facts: an injective endomorphism of a module of finite uniform dimension has essential
  range (`isEssential_range_of_injective`), and its relative form for an endomorphism that is
  injective on a submodule (`exists_smul_ne_zero_eq_of_injOn`).
-/

namespace DartLean.PIRPrimaryOre

universe u

open Ideal

section Nilpotent

variable {R : Type u} [Ring R] [IsPrincipalIdealRing R] (P : Ideal R) [P.IsTwoSided]

/-- **Jategaonkar 5.1** (nilpotent form): if `P` is a nilpotent two-sided ideal of a left PIR and
`d̄` is regular in `R ⧸ P`, then `P ⊆ R d` and `ℓ(d) = 0`. -/
theorem le_span_and_mul_eq_zero {t : ℕ} (ht : P ^ t = ⊥) {d : R}
    (hd : Ideal.Quotient.mk P d ∈ nonZeroDivisors (R ⧸ P)) :
    P ≤ span {d} ∧ ∀ x, x * d = 0 → x = 0 := by
  have hc : NilRank.IsRegMod P d := NilRank.isRegMod_iff.mpr hd
  obtain ⟨a, ha⟩ : ∃ a, span {d} ⊔ P = span {a} :=
    (IsPrincipalIdealRing.principal (span {d} ⊔ P)).principal
  obtain ⟨hreg, hpow⟩ := PIROre.gen_of_regMod hc ha
  obtain ⟨r₁, w₁, hw₁, hra⟩ : ∃ r₁ w₁, w₁ ∈ P ∧ a = r₁ * d + w₁ := by
    have : a ∈ span {d} ⊔ P := ha ▸ mem_span_singleton_self a
    obtain ⟨y, hy, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨r₁, rfl⟩ := mem_span_singleton'.mp hy
    exact ⟨r₁, w₁, hw₁, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y * a = w₁ := mem_span_singleton'.mp (by simpa using hpow w₁ hw₁ 1)
  have hyP : y ∈ P := hreg y (hy ▸ hw₁)
  have hynil : IsNilpotent y := ⟨t, by
    have := Ideal.pow_mem_pow hyP t
    rwa [ht, Submodule.mem_bot] at this⟩
  obtain ⟨v, hv⟩ := hynil.isUnit_one_sub
  have haD : a ∈ span {d} := by
    refine mem_span_singleton'.mpr ⟨(↑v⁻¹ : R) * r₁, ?_⟩
    have e : (1 - y) * a = r₁ * d := by rw [sub_mul, one_mul, hy, hra]; abel
    rw [mul_assoc, ← e, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
  have hPd : P ≤ span {d} :=
    le_sup_right.trans (ha.le.trans ((span_singleton_le_iff_mem _).mpr haD))
  obtain ⟨-, hpow'⟩ := PIROre.gen_of_regMod hc (sup_eq_left.mpr hPd)
  obtain ⟨m, hm⟩ := PIRJohnson.fitting d
  refine ⟨hPd, fun x hx => ?_⟩
  have hxP : x ∈ P := hc.2 x (by rw [hx]; exact P.zero_mem)
  refine hm (m + 1) (Nat.le_succ m) x (hpow' x hxP (m + 1)) ?_
  rw [pow_succ', ← mul_assoc, hx, zero_mul]

/-- **The right annihilator of a nonzero two-sided ideal `I` lies in `P`** (`P` nilpotent,
`R ⧸ P` prime). -/
theorem mem_of_forall_mul_eq_zero_of_ne_bot
    (hprime : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) {t : ℕ} (ht : P ^ t = ⊥)
    (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊥) {x : R} (hx : ∀ p ∈ I, p * x = 0) : x ∈ P := by
  let Z : Ideal R :=
    { carrier := {z | ∀ p ∈ I, p * z = 0}
      add_mem' := fun ha hb p hp => by rw [mul_add, ha p hp, hb p hp, add_zero]
      zero_mem' := fun p _ => mul_zero p
      smul_mem' := fun r z hz p hp => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hz _ (I.mul_mem_right r hp) }
  have hZ2 : Z.IsTwoSided := ⟨fun {z} r hz p hp => by rw [← mul_assoc, hz p hp, zero_mul]⟩
  obtain ⟨f, hf⟩ : ∃ f, Z = span {f} := (IsPrincipalIdealRing.principal Z).principal
  have : (span {f}).IsTwoSided := hf ▸ hZ2
  have hfZ : f ∈ Z := hf ▸ mem_span_singleton_self f
  have hZP : Z ≤ P := by
    by_cases hfn : IsNilpotent f
    · obtain ⟨n, hn⟩ := hfn
      refine NCAdicCompletion.PrincipalReduction.le_of_pow_le_of_prime hprime Z n ?_
      rw [hf, span_singleton_pow, hn, span_singleton_eq_bot.mpr rfl]
      exact bot_le
    · exfalso
      obtain ⟨-, hreg⟩ := PIRJohnson.johnson_third P hprime ⟨t, ht⟩ f hfn
      obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      exact hp0 (hreg p (hfZ p hp))
  exact hZP hx

end Nilpotent

section Module

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **An injective endomorphism of a module of finite uniform dimension has essential range**
(module form of `Goldie.isEssential_range_mulRight`). -/
theorem isEssential_range_of_injective (hdim : HasFiniteUniformDimension R M) {g : M →ₗ[R] M}
    (hg : Function.Injective g) : IsEssential (LinearMap.range g) := by
  intro L hL hcon
  have key : ∀ n : ℕ, HasIndepChain n (⊤ : Submodule R M) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
        refine ⟨L, LinearMap.range g, hL, le_top, le_top, disjoint_iff.mpr ?_, ?_⟩
        · rw [inf_comm]; exact hcon
        · have hmap := ih.map hg
          rwa [Submodule.map_top] at hmap
  have hle := (hasIndepChain_le_udim (key ((udim R M).toNat + 1))).trans (udim_eq_toNat hdim).le
  norm_cast at hle
  omega

/-- **Relative essentiality.**  Let `M` have finite uniform dimension and `g` an endomorphism
mapping a submodule `N` into itself, injectively.  Then every nonzero `x ∈ N` has a nonzero
multiple `r • x` in `g(N)`. -/
theorem exists_smul_ne_zero_eq_of_injOn (hdim : HasFiniteUniformDimension R M)
    (N : Submodule R M) (g : M →ₗ[R] M) (hgN : ∀ x ∈ N, g x ∈ N)
    (hinj : ∀ x ∈ N, g x = 0 → x = 0) {x : M} (hx : x ∈ N) (hx0 : x ≠ 0) :
    ∃ r : R, r • x ≠ 0 ∧ ∃ y ∈ N, g y = r • x := by
  have hdimN : HasFiniteUniformDimension R N :=
    PIRules.hasFiniteUniformDimension_of_injective N.subtype Subtype.val_injective hdim
  set g' : N →ₗ[R] N := g.restrict hgN
  have hg' : Function.Injective g' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact Subtype.ext (hinj y y.property (congrArg Subtype.val hy))
  have hL : (Submodule.span R {(⟨x, hx⟩ : N)}) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (isEssential_range_of_injective hdimN hg' _ hL)
  obtain ⟨⟨y, hyN⟩, hy⟩ := (Submodule.mem_inf.mp hz).1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hz).2
  refine ⟨r, fun h => hz0 ?_, y, hyN, ?_⟩
  · rw [← hr]
    exact Subtype.ext h
  · have := congrArg Subtype.val (hy.trans hr.symm)
    simpa [g'] using this

end Module

end DartLean.PIRPrimaryOre
