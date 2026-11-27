module

public import DartLean.Slop.Annihilators.LocallyDomainRickartHelpers
public import DartLean.Slop.RingTheorems.T_621
public import DartLean.Slop.RingTheorems.T_622
public import DartLean.Slop.RingTheorems.T_100215
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_42
public import DartLean.Slop.RingTheorems.T_309
public import DartLean.Slop.RingTheorems.T_209
public import DartLean.Slop.RingTheorems.T_101289
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100659` — ACC on principal ideals ∧ normal ⟹ Baer ∧ Goldie

`normal` (`P_118`) is commutative-only; commutativity is implied by normal (`T_101289_2`).

**Proof.**  Uncited (the closest standard
fact is "locally a domain with finitely many minimal primes ⟹ finite product of domains",
Stacks §10.37, with ACCP replacing the finiteness of minimal primes).
1. *Left Rickart* (`LocallyDomainRickart.P_72_left_of_accp`).  Every `R_𝔪` is a domain, so
   `a b = 0` gives `b = b c` with `c ∈ ann a`.  Iterating, `b = c₀, c₁, c₂, …` in `ann a` with
   `cₖ = cₖ cₖ₊₁`; ACCP stops `c₀ R ⊆ c₁ R ⊆ ⋯`, and the last term is an idempotent `f ∈ ann a`
   with `b = b f`.  A maximal (ACCP) principal ideal `e R ⊆ ann a` with `e` idempotent then
   absorbs every such `f` (compare with `e + f - e f`), so `b = b e` on `ann a` and
   `ann a = R e`.
2. *Baer.*  ACCP ⟹ orthogonally finite (`T_117`), and orthogonally finite ∧ Rickart ⟹ Baer
   (Small, `T_621`).
3. *Goldie.*  Orthogonally finite ∧ Baer ⟹ ACC on annihilators (`T_622`); normal ⟹ reduced ⟹
   semiprime (`T_309`, `T_42`), commutative ⟹ PI (`T_209`), so Baer ⟹ CS (`T_100215`), and
   orthogonally finite ∧ CS ⟹ finite uniform dimension (`P_85_left_of_P_110_left`).  Goldie is
   ACC on annihilators ∧ finite uniform dimension (`T_116`).

Only "every `R_𝔪` is a domain" is used from `normal`.  ACCP cannot be dropped (an infinite product
of fields is normal, not Goldie).
-/

variable {R : Type u} [Ring R]

/-- ACCP ∧ normal ⟹ left Rickart (step 1). -/
theorem T_100659_rickart : P_88.left R ∧ P_118 R → P_72.left R := by
  rintro ⟨h88, ⟨hc, h118⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact LocallyDomainRickart.P_72_left_of_accp (fun m _ => (h118 m).1) h88

/-- **T_100659** (matching `T_100659/LOG.yaml`, side codes `2:88 ∧ 0:118 ⟹ 0:7 ∧ 2:86`):
"ring is ACC principal on the left AND ring is normal ===> ring is Baer AND ring is Goldie on the
left". -/
@[dart_ring_theorem]
theorem T_100659 : P_88.left R ∧ P_118 R → P_7 R ∧ P_86.left R := by
  rintro ⟨h88, h118⟩
  have h1 : P_1 R := T_101289_2 h118
  have h39 : P_39 R := T_117_of_left h88
  have h7 : P_7 R := P_7_of_P_39_of_P_72_left h39 (T_100659_rickart ⟨h88, h118⟩)
  have h11 : P_11 R := (T_42.mp (T_309 h118)).2
  have h110 : P_110.left R := ((and_congr_right_iff.mp (and_congr_right_iff.mp T_100215 h11) (T_209 h1))).mpr h7
  refine ⟨h7, T_116_mirror.mpr ⟨(T_622 ⟨h39, h7⟩).1, ?_⟩⟩
  exact CSOrthFinite.P_85_left_of_P_110_left h39 h110

/-- **T_100659, mirror** (side codes `3:88 ∧ 0:118 ⟹ 0:7 ∧ 3:86`). -/
theorem T_100659_right : P_88.right R ∧ P_118 R → P_7 R ∧ P_86.right R := by
  rintro ⟨h88, h118⟩
  obtain ⟨h7, h86⟩ := T_100659 (R := Rᵐᵒᵖ) ⟨h88, P_118.symmetric h118⟩
  exact ⟨(SymmetricRingProperty.symmetric_iff' R P_7).mpr h7, h86⟩

end DartLean
