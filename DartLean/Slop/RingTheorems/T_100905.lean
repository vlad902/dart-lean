module

public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_100120

@[expose] public section

universe u

namespace DartLean

/-! # `T_100905` — distributive ∧ CS ⟹ Ikeda–Nakayama (same side)

**Proof** (left-handed; no literature source found — Camillo–Nicholson–Yousif, *Ikeda–Nakayama
rings*, J. Algebra 226 (2000), and DaRT's publications were searched).  Let `R` be left
distributive and left CS, let `A, B` be left ideals and `(A ∩ B) x = 0`.

1. Right multiplication by `x` preserves this intersection: if `a x = b x` with
   `a ∈ A`, `b ∈ B`, then `a ∈ A ∩ (B + K)` with `K = l(x)`, so by distributivity
   `a = c + k` with `c ∈ A ∩ B`, `k ∈ K`, and `a x = c x + k x = 0`.  So `Ax ∩ Bx = 0`.
2. If `Ax = 0` or `Bx = 0` we are done.  Otherwise CS gives summands `D_A ⊇ Ax`, `D_B ⊇ Bx` with
   `Ax`, `Bx` essential in them; essentiality and `Ax ∩ Bx = 0` force `D_A ∩ D_B = 0`.
3. Write `D_A = Re`, `D_B = Rg` (`d e = d` on `D_A`, `d g = d` on `D_B`).  Idempotents are central
   in a distributive ring (`P_40_of_distrib`), so `g e = e g ∈ D_A ∩ D_B`, i.e. `g e = 0`.
4. `x = (x - x e) + x e` with `A (x - x e) = 0` (since `a x e = a x`) and
   `B x e = B x g e = 0`.
-/

namespace DistribCSIN

variable {R : Type u} [Ring R]

/-- A direct summand `D` of `R` (as a left module) has a right unit `e ∈ D`: `d e = d` on `D`. -/
theorem exists_right_unit_of_isCompl {D D' : Ideal R} (h : IsCompl D D') :
    ∃ e ∈ D, ∀ d ∈ D, d * e = d := by
  have h1 : (1 : R) ∈ D ⊔ D' := h.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, e', he', hsum⟩ := Submodule.mem_sup.mp h1
  refine ⟨e, he, fun d hd => ?_⟩
  have hde' : d * e' ∈ D ⊓ D' := by
    refine Submodule.mem_inf.mpr ⟨?_, D'.mul_mem_left d he'⟩
    have : d * e' = d - d * e := by
      rw [eq_sub_iff_add_eq, ← mul_add, add_comm e' e, hsum, mul_one]
    rw [this]; exact D.sub_mem hd (D.mul_mem_left d he)
  rw [h.inf_eq_bot, Submodule.mem_bot] at hde'
  calc d * e = d * (e + e') - d * e' := by noncomm_ring
    _ = d := by rw [hsum, hde', mul_one, sub_zero]

/-- In a left distributive ring, if `(A ⊓ B) x = 0` then `A x ⊓ B x = 0`. -/
theorem map_inf_map_eq_bot (hd : P_104.left R) {A B : Ideal R} {x : R}
    (hx : ∀ y ∈ A ⊓ B, y * x = 0) :
    Submodule.map (LinearMap.toSpanSingleton R R x) A ⊓
      Submodule.map (LinearMap.toSpanSingleton R R x) B = ⊥ := by
  dsimp [P_104, RingProperty.left] at hd
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨hya, hyb⟩ := Submodule.mem_inf.mp hy
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hya
  obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp hyb
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hab ⊢
  rw [Submodule.mem_bot]
  let K : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R x)
  have hmem : a ∈ A ⊓ (B ⊔ K) := by
    refine Submodule.mem_inf.mpr ⟨ha, Submodule.mem_sup.mpr ⟨b, hb, a - b, ?_, by abel⟩⟩
    simp [K, sub_mul, hab]
  rw [hd A B K] at hmem
  obtain ⟨c, hc, k, hk, rfl⟩ := Submodule.mem_sup.mp hmem
  have hk' : k * x = 0 := by simpa [K] using hk.2
  rw [add_mul, hx c hc, hk', add_zero]

/-- Left distributive ∧ left CS ⟹ left Ikeda–Nakayama. -/
theorem P_106_left_of_P_104_left_of_P_110_left (hd : P_104.left R) (hcs : P_110.left R) :
    P_106.left R := by
  have hab : ∀ e : R, IsIdempotentElem e → ∀ y : R, e * y = y * e := P_40_of_distrib hd
  have hH := @map_inf_map_eq_bot R _ hd
  dsimp [P_110, P_106, RingProperty.left] at hcs ⊢
  intro A B x
  constructor
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]
  intro hx
  have hAB := hH hx
  set f := LinearMap.toSpanSingleton R R x
  have mem : ∀ (C : Ideal R), ∀ a ∈ C, a * x ∈ Submodule.map f C := fun C a ha =>
    Submodule.mem_map.mpr ⟨a, ha, by simp [f]⟩
  by_cases hA : Submodule.map f A = ⊥
  · refine ⟨x, 0, fun a ha => ?_, fun _ _ => mul_zero _, (add_zero x).symm⟩
    have := mem A a ha
    rwa [hA, Submodule.mem_bot] at this
  by_cases hB : Submodule.map f B = ⊥
  · refine ⟨0, x, fun _ _ => mul_zero _, fun b hb => ?_, (zero_add x).symm⟩
    have := mem B b hb
    rwa [hB, Submodule.mem_bot] at this
  obtain ⟨DA, ⟨DA', hA'⟩, hessA⟩ := hcs _ hA
  obtain ⟨DB, ⟨DB', hB'⟩, hessB⟩ := hcs _ hB
  obtain ⟨e, heD, he⟩ := exists_right_unit_of_isCompl hA'
  obtain ⟨g, hgD, hg⟩ := exists_right_unit_of_isCompl hB'
  have hdisj : DA ⊓ DB = ⊥ := by
    by_contra hne
    have h1 := hessA.2 (DA ⊓ DB) inf_le_left hne
    have h2 := hessB.2 (Submodule.map f A ⊓ (DA ⊓ DB)) (inf_le_right.trans inf_le_right) h1
    apply h2
    rw [eq_bot_iff, ← hAB]
    intro y hy
    exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp (Submodule.mem_inf.mp hy).2).1,
      (Submodule.mem_inf.mp hy).1⟩
  have hee : IsIdempotentElem e := he e heD
  have hge : g * e = 0 := by
    have h1 : g * e ∈ DA := DA.mul_mem_left g heD
    have h2 : g * e ∈ DB := by rw [← hab e hee g]; exact DB.mul_mem_left e hgD
    have : g * e ∈ DA ⊓ DB := Submodule.mem_inf.mpr ⟨h1, h2⟩
    rwa [hdisj, Submodule.mem_bot] at this
  refine ⟨x - x * e, x * e, fun a ha => ?_, fun b hb => ?_, by abel⟩
  · have := he _ (hessA.1 (mem A a ha))
    rw [mul_sub, ← mul_assoc, this, sub_self]
  · have h := hg _ (hessB.1 (mem B b hb))
    rw [← mul_assoc, ← h, mul_assoc, hge, mul_zero]

end DistribCSIN

variable {R : Type u} [Ring R]

/-- **T_100905** (DaRT side codes `2 ∧ 2 ⟹ 2`): *left distributive ∧ left CS ⟹ left Ikeda–Nakayama*. -/
@[dart_ring_theorem]
theorem T_100905 : P_104.left R ∧ P_110.left R → P_106.left R :=
  fun ⟨hd, hcs⟩ => DistribCSIN.P_106_left_of_P_104_left_of_P_110_left hd hcs

/-- Mirror of **T_100905**: *right distributive ∧ right CS ⟹ right Ikeda–Nakayama*. -/
theorem T_100905_mirror : P_104.right R ∧ P_110.right R → P_106.right R :=
  fun ⟨hd, hcs⟩ => DistribCSIN.P_106_left_of_P_104_left_of_P_110_left (R := Rᵐᵒᵖ) hd hcs

end DartLean
