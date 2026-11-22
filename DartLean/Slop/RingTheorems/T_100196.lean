module

public import DartLean.Slop.Socle.LoewyLength
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.RingProperties.P_20.Def

/-! # T_100196: `R ⧸ J` semisimple and `J² = 0` give ACC/DCC on annihilators

Namespace `T100196`, Nicholson–Yousif 3.39: `R⧸J`, `Rᵐᵒᵖ⧸J` semisimple ∧ J²=0 ⟹ P_89 ∧ P_90
(`P_89_P_90`); `stabilizes_of_jacobson_le` (mono/antitone chains of left ideals ⊇ J stabilize when
R⧸J semisimple); `T100196.of_P_24` (P_24 ∧ J*J=⊥ ⟹ P_89, P_90 both sides);
`T_100196_le`/`T_100196_op` (P_24 ∧ Loewy ≤ 2, either side).
-/

@[expose] public section

universe u

namespace DartLean

open MulOpposite

namespace T100196

variable {T : Type u} [Ring T]

/-- If `T ⧸ J(T)` is semisimple, every monotone or antitone sequence of left ideals containing
`J(T)` stabilizes: such left ideals correspond to left ideals of the semisimple (hence Noetherian
and Artinian) ring `T ⧸ J(T)`. -/
theorem stabilizes_of_jacobson_le (hss : IsSemisimpleRing (T ⧸ Ring.jacobson T))
    {g : ℕ → Ideal T} (hJ : ∀ n, Ring.jacobson T ≤ g n) (hg : Monotone g ∨ Antitone g) :
    ∃ n, ∀ m, n ≤ m → g m = g n := by
  let π := Ideal.Quotient.mk (Ring.jacobson T)
  have key : ∀ n, Ideal.comap π (Ideal.map π (g n)) = g n := fun n => by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr (hJ n)
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, n ≤ m → Ideal.map π (g n) = Ideal.map π (g m) := by
    rcases hg with hg | hg
    · exact WellFoundedGT.monotone_chain_condition
        ⟨fun n => Ideal.map π (g n), fun _ _ h => Ideal.map_mono (hg h)⟩
    · exact WellFoundedLT.antitone_chain_condition (fun _ _ h => Ideal.map_mono (hg h))
  exact ⟨n, fun m hm => by rw [← key m, ← key n, hn m hm]⟩

/-- The left ideal `l(r(A) ∩ J)`. -/
def L (A : Set T) : Ideal T where
  carrier := {b | ∀ x, (∀ a ∈ A, a * x = 0) → x ∈ Ring.jacobson T → b * x = 0}
  add_mem' {b c} hb hc x hx hxJ := by rw [add_mul, hb x hx hxJ, hc x hx hxJ, add_zero]
  zero_mem' x _ _ := zero_mul x
  smul_mem' c b hb x hx hxJ := by rw [smul_eq_mul, mul_assoc, hb x hx hxJ, mul_zero]

/-- The right annihilator `r(A)`, as a left ideal of `Tᵐᵒᵖ`. -/
def Rr (A : Set T) : Ideal Tᵐᵒᵖ where
  carrier := {x | ∀ a ∈ A, a * x.unop = 0}
  add_mem' {x y} hx hy a ha := by rw [unop_add, mul_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := by rw [unop_zero, mul_zero]
  smul_mem' c x hx a ha := by
    rw [smul_eq_mul, unop_mul, ← mul_assoc, hx a ha, zero_mul]

/-- The right ideal `r(A) + J`, as a left ideal of `Tᵐᵒᵖ`. -/
def G (A : Set T) : Ideal Tᵐᵒᵖ := Rr A ⊔ Ring.jacobson Tᵐᵒᵖ

theorem L_mono {A B : Set T} (h : A ⊆ B) : L A ≤ L B :=
  fun _ hb x hx hxJ => hb x (fun a ha => hx a (h ha)) hxJ

theorem G_anti {A B : Set T} (h : A ⊆ B) : G B ≤ G A :=
  sup_le_sup_right (fun _ hx a ha => hx a (h ha)) _

theorem jacobson_le_L (hJ : ∀ a ∈ Ring.jacobson T, ∀ b ∈ Ring.jacobson T, a * b = 0)
    (A : Set T) : Ring.jacobson T ≤ L A :=
  fun b hb x _ hxJ => hJ b hb x hxJ

theorem jacobson_le_G (A : Set T) : Ring.jacobson Tᵐᵒᵖ ≤ G A := le_sup_right

/-- The modular-law step of Nicholson–Yousif, Lemma 3.39: if `A ⊆ B`, `A` is a left annihilator,
`l(r(B) ∩ J) ⊆ l(r(A) ∩ J)` and `r(A) + J ⊆ r(B) + J`, then `B ⊆ A`. -/
theorem subset_of_eq {A B : Set T} (hAB : A ⊆ B) (hA : ∃ X : Set T, A = {a | ∀ x ∈ X, a * x = 0})
    (hL : L B ≤ L A) (hG : G A ≤ G B) : B ⊆ A := by
  obtain ⟨X, rfl⟩ := hA
  intro b hb x hxX
  have hxA : op x ∈ Rr {a : T | ∀ x ∈ X, a * x = 0} := fun a ha => ha x hxX
  obtain ⟨y, hy, j, hj, hyj⟩ := Submodule.mem_sup.mp (hG (le_sup_left (b := Ring.jacobson Tᵐᵒᵖ)
    hxA))
  have hjJ : j.unop ∈ Ring.jacobson T :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by rwa [op_unop])
  have hxe : x = y.unop + j.unop := by rw [← unop_add, hyj, unop_op]
  have hjA : ∀ a ∈ {a : T | ∀ x ∈ X, a * x = 0}, a * j.unop = 0 := fun a ha => by
    have h1 : a * x = 0 := ha x hxX
    have h2 : a * y.unop = 0 := hy a (hAB ha)
    rw [hxe, mul_add, h2, zero_add] at h1
    exact h1
  have hbL : b ∈ L B := fun z hz _ => hz b hb
  rw [hxe, mul_add, hy b hb, hL hbL j.unop hjA hjJ, add_zero]

/-- **Nicholson–Yousif, Lemma 3.39** (one side). If `T ⧸ J(T)` and `Tᵐᵒᵖ ⧸ J(Tᵐᵒᵖ)` are
semisimple and `J(T)² = 0`, then `T` has ACC and DCC on left annihilators. -/
theorem P_89_P_90 (hss : IsSemisimpleRing (T ⧸ Ring.jacobson T))
    (hssop : IsSemisimpleRing (Tᵐᵒᵖ ⧸ Ring.jacobson Tᵐᵒᵖ))
    (hJ : ∀ a ∈ Ring.jacobson T, ∀ b ∈ Ring.jacobson T, a * b = 0) :
    P_89.toPred T ∧ P_90.toPred T := by
  constructor
  · intro f hann hmono
    have hm : Monotone f := monotone_nat_of_le_succ hmono
    obtain ⟨n₁, h₁⟩ := stabilizes_of_jacobson_le hss (g := fun n => L (f n))
      (fun n => jacobson_le_L hJ _) (Or.inl fun _ _ h => L_mono (hm h))
    obtain ⟨n₂, h₂⟩ := stabilizes_of_jacobson_le hssop (g := fun n => G (f n))
      (fun n => jacobson_le_G _) (Or.inr fun _ _ h => G_anti (hm h))
    refine ⟨max n₁ n₂, subset_of_eq (hmono _) (hann _) ?_ ?_⟩
    · rw [h₁ (max n₁ n₂ + 1) (by omega), h₁ (max n₁ n₂) (by omega)]
    · rw [h₂ (max n₁ n₂ + 1) (by omega), h₂ (max n₁ n₂) (by omega)]
  · intro f hann hanti
    have ha : Antitone f := antitone_nat_of_succ_le hanti
    obtain ⟨n₁, h₁⟩ := stabilizes_of_jacobson_le hss (g := fun n => L (f n))
      (fun n => jacobson_le_L hJ _) (Or.inr fun _ _ h => L_mono (ha h))
    obtain ⟨n₂, h₂⟩ := stabilizes_of_jacobson_le hssop (g := fun n => G (f n))
      (fun n => jacobson_le_G _) (Or.inl fun _ _ h => G_anti (ha h))
    refine ⟨max n₁ n₂, subset_of_eq (hanti _) (hann _) ?_ ?_⟩
    · rw [h₁ (max n₁ n₂ + 1) (by omega), h₁ (max n₁ n₂) (by omega)]
    · rw [h₂ (max n₁ n₂ + 1) (by omega), h₂ (max n₁ n₂) (by omega)]

end T100196

variable {R : Type u} [Ring R]

/-- Elementwise form of `J(R) * J(R) = ⊥`. -/
theorem T100196.mul_eq_zero_of_jacobson_mul_eq_bot (h : Ring.jacobson R * Ring.jacobson R = ⊥) :
    ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R, a * b = 0 := fun a ha b hb => by
  have := Ideal.mul_mem_mul ha hb
  rwa [h, Ideal.mem_bot] at this

/-- **Generalized form of T_100196**: semilocal (`P_24`) with `J(R)² = 0` (equivalently, for a
semilocal ring, left or right Loewy length `≤ 2`) implies ACC and DCC on left and right
annihilators. -/
theorem T100196.of_P_24 (h24 : P_24 R) (hJ : Ring.jacobson R * Ring.jacobson R = ⊥) :
    (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) := by
  have hss := isSemisimpleRing_quotient_jacobson_of_P_24 h24
  have hssop := isSemisimpleRing_quotient_jacobson_of_P_24 (P_24.symmetric h24)
  have hJop : Ring.jacobson Rᵐᵒᵖ * Ring.jacobson Rᵐᵒᵖ = ⊥ :=
    jacobson_mul_jacobson_op_eq_bot_iff.mpr hJ
  have hssop' : IsSemisimpleRing (Rᵐᵒᵖᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_of_P_24 (P_24.symmetric (P_24.symmetric h24))
  obtain ⟨h89, h90⟩ := T100196.P_89_P_90 hss hssop (T100196.mul_eq_zero_of_jacobson_mul_eq_bot hJ)
  obtain ⟨h89', h90'⟩ := T100196.P_89_P_90 hssop hssop'
    (T100196.mul_eq_zero_of_jacobson_mul_eq_bot hJop)
  exact ⟨⟨h89, h89'⟩, ⟨h90, h90'⟩⟩

/-- *"ring is semiprimary AND has Loewy length `≤ 2` on the right ===> ring is ACC annihilator
(both sides) AND DCC annihilator (both sides)."*

**Citation** (`T_100196/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Mathematics 158, Cambridge University Press (2003) (DaRT `PUB_000034`),
Lemma 3.39, p. 76: "Suppose R is semiprimary and J² = 0. Then R has ACC and DCC on left and
right annihilators." For a semiprimary ring right Loewy length `≤ 2` is equivalent to `J² = 0`
(`loewyLengthRight_le_two_iff_of_isSemiprimaryRing`).

**Strengthening.** Only `J² = 0` and semilocality (`P_24`, `R ⧸ J` semisimple) are used, and right
Loewy length `≤ 2` already gives `J² = 0` for *every* ring
(`jacobson_mul_jacobson_eq_bot_of_loewyLengthRight_le_two`), so the hypothesis "semiprimary" is
weakened to "semilocal", and the rows and `T_100196_le` are stated in that form (the entry's semiprimary
row is the corollary `T_100196_semiprimary`); semilocal with `J² = 0` is automatically
semiprimary. Semilocality cannot be dropped: the eventually-constant sequences in `∏ 𝔽₂` have
Loewy length 2 but no ACC on annihilators. The side of the Loewy length is immaterial
(`T_100196_op`). -/
theorem T_100196_le (h24 : P_24 R) (hL : loewyLengthRight R ≤ 2) :
    (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) :=
  T100196.of_P_24 h24 (jacobson_mul_jacobson_eq_bot_of_loewyLengthRight_le_two hL)

/-- The left-Loewy mirror of `T_100196` that DaRT generates from `symmetric: false`. -/
theorem T_100196_op (h24 : P_24 R) (hL : loewyLengthLeft R ≤ 2) :
    (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) :=
  T100196.of_P_24 h24 (jacobson_mul_jacobson_eq_bot_of_loewyLengthLeft_le_two hL)

/-- The entry's row as written (semiprimary in place of semilocal), as a corollary. -/
theorem T_100196_semiprimary (h20 : P_20 R) (hL : loewyLengthRight R ≤ 2) :
    (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) :=
  have : IsSemiprimaryRing R := h20
  T_100196_le (inferInstanceAs (IsArtinianRing (R ⧸ Ring.jacobson R))) hL

/-- **T_100196** (`T_100196/LOG.yaml`), the row's exact value `0` of `T_100196_le`. -/
@[dart_ring_theorem]
theorem T_100196 : P_24 R ∧ loewyLengthLeft Rᵐᵒᵖ = 0 →
    (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) := fun ⟨h, hL⟩ =>
  T_100196_le h (show loewyLengthLeft Rᵐᵒᵖ ≤ 2 by rw [hL]; exact zero_le)

/-- **T_100196_2** (`T_100196/LOG_2.yaml`), the row's exact value `2` of `T_100196_le`. -/
@[dart_ring_theorem]
theorem T_100196_2 : P_24 R ∧ loewyLengthLeft Rᵐᵒᵖ = 2 →
    (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) := fun ⟨h, hL⟩ =>
  T_100196_le h hL.le

end DartLean
