module

public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.Slop.RingTheorems.T_78

@[expose] public section

universe u

namespace DartLean

/-! # `T_100087` — ACC on left annihilators + right P-injective + right IN ⟹ left Noetherian

**Citation** (`T_100087/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, GTM 189 (1999),
Exercise 15.3, p. 419: a right self-injective ring with ACC on left annihilators is QF.  The
double-annihilator facts used are Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Lemma 1.1 /
Cor. 1.38 and Lemma 5.1.

**Generalization over the entry.**  The entry is `P_90.right ∧ P_80.right ⟹ P_19`
(`T_100087_entry` below).  The proof only uses `l(r(L)) = L` for finitely generated left ideals
`L`, which already follows from right P-injectivity (`l(r(a)) = Ra`) plus right Ikeda–Nakayama
(`l(r(a) ∩ r(b)) = l(r(a)) + l(r(b))`).  So the main theorem `T_100087` is
`P_90.right ∧ P_95.right ∧ P_106.right ⟹ P_64.left` (beyond Lam's statement); the entry is
recovered with `P_80 ⟹ P_95` (DaRT), `P_80 ⟹ P_106` (`T_100139`) and `T_78_mirror`
(left Noetherian ∧ right self-injective ⟹ QF).  The mirror (`T_100087_mirror`) holds too. -/

variable {R : Type u} [Ring R]

/-- **T_100087, generalized** (DaRT side codes `3 ∧ 3 ∧ 3 ⟹ 2`): *ACC on left annihilators ∧ right
P-injective ∧ right Ikeda–Nakayama ⟹ left Noetherian*. -/
@[dart_ring_theorem]
theorem T_100087 : P_90.right R ∧ P_95.right R ∧ P_106.right R → P_64.left R :=
  fun ⟨hd, hp, hin⟩ => P_64_left_of_P_90_right_of_P_95_right_of_P_106_right hd hp hin

/-- Mirror of `T_100087`: *ACC on right annihilators ∧ left P-injective ∧ left IN ⟹ right
Noetherian*. -/
theorem T_100087_mirror : P_90.left R ∧ P_95.left R ∧ P_106.left R → P_64.right R :=
  fun ⟨hd, hp, hin⟩ => isNoetherianRing_op_of_P_90_of_P_95_of_P_106 hd hp hin

/-- **T_100087 as stated** (Lam, *Lectures*, Ex. 15.3): *ACC on left annihilators ∧ right
self-injective ⟹ QF*. -/
theorem T_100087_entry : P_90.right R ∧ P_80.right R → P_19 R := fun ⟨hd, hinj⟩ =>
  T_78_mirror.mpr ⟨T_100087 ⟨hd, pInjective_of_injective (R := Rᵐᵒᵖ) hinj,
    P_106_left_of_injective (R := Rᵐᵒᵖ) hinj⟩, hinj⟩

end DartLean
