module

public import DartLean.Slop.Distributive.SerialPInjectiveHelpers
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100872` — left serial ∧ left P-injective ∧ ACC on left annihilators ⟹ quasi-Frobenius

**Citation.**  None: this project's own proof.  It uses Rutter's theorem (Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP 2003, Prop. 5.15: left P-injective with ACC on left annihilators ⟹
right Artinian) and the annihilator-length (Dieudonné) engine of `PIRSerial.P_19_of_eqCond`; a
search of the held QF / P-injective / serial literature found no statement of the rule itself.

**Generalization over the entry.**  The entry (T_100872) is *left Noetherian ∧ left serial ∧ right dual
⟹ QF* (`2:64 ∧ 2:77 ∧ 3:91 ⟹ 0:19`, kept as `T_100872_entry`).  Right duality is only used through
left P-injectivity (`T_475_mirror`), and left Noetherian only through ACC on left annihilators.

**Proof** (`SerialPInj.P_19_of_P_89_left_of_P_77_left_of_P_95_left`).
1. Rutter: `R` is right Artinian, hence semiprimary; left serial + semiprimary ⟹ left Artinian
   (`P_63_left_of_P_77_left_of_P_20`).  `R` is right serial (`T_100871`), and every local idempotent `e` has `Re`, `eR`
   uniserial.
2. `J y = 0 ⟹ y J = 0`: for `y = c y` with `c` local, `R y` is simple, so `y j ≠ 0` would give
   `l(y j) = l(y)` and, by P-injectivity, `y = y j t`, i.e. `y = 0`.
3. `x J = 0 ⟹ J x = 0`, by counting socle types: for local `e, f` let `SocR e f` (resp. `SocL e f`)
   say some nonzero `z ∈ eRf` has `z J = 0` (resp. `J z = 0`).  Step 2 gives `SocL ⊆ SocR`;
   uniseriality makes `SocR e ·` and `SocL · f` single isomorphism classes; a choice `τ` of
   `SocL`-partners induces an injective, hence surjective, self-map of the finite set of classes of
   a complete set of local idempotents, so `SocR = SocL`.
4. Steps 2–3 with uniseriality give the elementwise Dieudonné condition on both sides, and the
   annihilator-length engine (`PIRSerial.P_19_of_eqCond`) shows `R` is dual on both sides, hence QF.

The proof needs neither a reduction to a basic ring by Morita equivalence nor a comparison of the
lengths of `_R R` and `R_R`; the socle-type count suffices. -/

variable {R : Type u} [Ring R]

/-- **T_100872, generalized** (`2:89 ∧ 2:77 ∧ 2:95 ⟹ 0:19`): *left ACC on annihilators ∧ left serial ∧
left P-injective ⟹ quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_100872 : P_89.left R ∧ P_77.left R ∧ P_95.left R → P_19 R :=
  fun ⟨h89, h77, h95⟩ => SerialPInj.P_19_of_P_89_left_of_P_77_left_of_P_95_left h89 h77 h95

/-- The mirror of `T_100872`. -/
theorem T_100872_right : P_89.right R ∧ P_77.right R ∧ P_95.right R → P_19 R :=
  fun ⟨h89, h77, h95⟩ => (P_19.symmetric_iff R).mpr (T_100872 (R := Rᵐᵒᵖ) ⟨h89, h77, h95⟩)

/-- **T_100872** as stated (`2:64 ∧ 2:77 ∧ 3:91 ⟹ 0:19`): *left Noetherian ∧ left serial ∧ right dual
⟹ quasi-Frobenius.* -/
theorem T_100872_entry : P_64.left R ∧ P_77.left R ∧ P_91.right R → P_19 R :=
  fun ⟨h64, h77, h91⟩ =>
    T_100872 ⟨DistributiveNoetherianDuo.P_89_left_of_noetherian h64, h77, T_475_mirror h91⟩

end DartLean
