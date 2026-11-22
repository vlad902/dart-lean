module

public import DartLean.Slop.Socle.LoewyEvConst
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

universe u

namespace DartLean

/-! # Loewy length: two reusable value lemmas

* **Socle a maximal ideal** (`loewyLengthLeft_eq_two_of_exists_mul_sub_one`): if the elements
  satisfying `P` lie in the socle, every other element is left invertible modulo `P`, and `R` is
  not semisimple, then the socle is `{x | P x}`, a maximal left ideal, so the Loewy length is `2`.
  This is the shape of the "scalar + finite rank" rings and of Bergman's rings, whose socle
  quotient is a field.
* **`ω + 1`** (`loewyLengthLeft_eq_omega0_add_one`): if `R ⧸ J(R)` is semisimple, `J(R)` is not
  nilpotent, but each `x ∈ J(R)` is killed by some power `J(R)^k`, then the Loewy series is
  `Lₖ = r.ann(Jᵏ)` for finite `k`, never `R`, with union `L_ω = J(R)`; so `L_{ω+1} = R`.
-/

section Two

variable {A : Type u} [Ring A]

/-- **Loewy length `2` when the socle quotient is a division ring** (left). -/
theorem loewyLengthLeft_eq_two_of_exists_mul_sub_one {P : A → Prop}
    (hsoc : ∀ x, P x → x ∈ Ring.socle A) (hinv : ∀ x, ¬ P x → ∃ y, P (y * x - 1))
    (hns : ¬ IsSemisimpleRing A) : loewyLengthLeft A = 2 := by
  have hmem := mem_socle_iff_of_exists_mul_sub_one hsoc hinv hns
  apply loewyLengthLeft_eq_two_of_socle_isCoatom
  refine ⟨fun h => hns ((socle_eq_top_iff_isSemisimpleRing A).mp h), fun I hI => ?_⟩
  obtain ⟨x, hxI, hxS⟩ := IsConcreteLE.exists_of_lt hI
  obtain ⟨y, hy⟩ := hinv x fun h => hxS ((hmem x).2 h)
  have h1 : y * x - 1 ∈ I := hI.le ((hmem _).2 hy)
  rw [Ideal.eq_top_iff_one]
  have := sub_mem (I.mul_mem_left y hxI) h1
  rwa [sub_sub_cancel] at this

/-- **Loewy length `2` when the socle quotient is a division ring** (right). -/
theorem loewyLengthRight_eq_two_of_exists_mul_sub_one {P : A → Prop}
    (hsoc : ∀ x, P x → MulOpposite.op x ∈ Ring.socle Aᵐᵒᵖ)
    (hinv : ∀ x, ¬ P x → ∃ y, P (x * y - 1))
    (hns : ¬ IsSemisimpleRing A) : loewyLengthRight A = 2 :=
  loewyLengthLeft_eq_two_of_exists_mul_sub_one (A := Aᵐᵒᵖ) (P := fun z => P z.unop)
    (fun z hz => hsoc z.unop hz)
    (fun z hz => by
      obtain ⟨y, hy⟩ := hinv z.unop hz
      exact ⟨MulOpposite.op y, by simpa using hy⟩)
    (fun h => hns (isSemisimpleRing_mulOpposite_iff.mp h))

end Two

section Omega

variable {R : Type u} [Ring R]

/-- `R ⧸ J(R)` is a semisimple left `R`-module when it is a semisimple ring. -/
theorem isSemisimpleModule_quotient_jacobson_of_isSemisimpleRing [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleModule R (R ⧸ Ring.jacobson R) := by
  have hT : Module.IsTorsionBySet R (R ⧸ Ring.jacobson R) (Ring.jacobson R) := by
    rintro x ⟨a, ha⟩
    induction x using Submodule.Quotient.induction_on with
    | H r =>
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right r _ ha
  let _ := hT.module
  exact hT.isSemisimpleModule_iff.mp inferInstance

/-- **Loewy length `ω + 1`** (left): `R ⧸ J(R)` semisimple, `J(R)ⁿ ≠ 0` for all `n`, and every
`x ∈ J(R)` annihilated by some `J(R)^k`. -/
theorem loewyLengthLeft_eq_omega0_add_one [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (hJ : ∀ n : ℕ, Ring.jacobson R ^ n ≠ ⊥)
    (hloc : ∀ x ∈ Ring.jacobson R, ∃ k : ℕ, ∀ a ∈ Ring.jacobson R ^ k, a * x = 0) :
    loewyLengthLeft R = ((Ordinal.omega0.{u} + 1 : Ordinal.{u}) : WithTop Ordinal.{u}) := by
  -- `L_ω ≤ ⨆ₙ Lₙ`
  have hω : loewySeries R R Ordinal.omega0 ≤ ⨆ n : ℕ, loewySeries R R n := by
    rw [loewySeries_limit Ordinal.isSuccLimit_omega0]
    refine iSup_le fun β => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp β.property
    rw [hn]
    exact le_iSup (fun n : ℕ => loewySeries R R (n : Ordinal.{u})) n
  -- `L_ω ≠ ⊤`
  have hne : ¬ loewySeries R R Ordinal.omega0 = ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ ⨆ n : ℕ, loewySeries R R n := hω (htop ▸ Submodule.mem_top)
    have hdir : Directed (· ≤ ·) (fun n : ℕ => loewySeries R R n) :=
      Monotone.directed_le fun a b hab => loewySeries_mono (by exact_mod_cast hab)
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp h1
    refine hJ n (eq_bot_iff.mpr fun a ha => ?_)
    have := (mem_loewySeries_nat_iff n).1 hn a ha
    rw [mul_one] at this
    exact (Submodule.mem_bot R).2 this
  -- `J ≤ L_ω`
  have hJω : Ring.jacobson R ≤ loewySeries R R Ordinal.omega0 := by
    intro x hx
    obtain ⟨k, hk⟩ := hloc x hx
    exact loewySeries_mono (Ordinal.natCast_lt_omega0 k).le ((mem_loewySeries_nat_iff k).2 hk)
  -- `L_{ω+1} = ⊤`
  have htop : loewySeries R R (Ordinal.omega0 + 1) = ⊤ := by
    rw [loewySeries_add_one, eq_top_iff]
    refine le_trans ?_ (socleSucc_mono hJω)
    rw [(socleSucc_eq_top_iff).2 isSemisimpleModule_quotient_jacobson_of_isSemisimpleRing]
  have hle : loewyLengthLeft R ≤ ((Ordinal.omega0 + 1 : Ordinal.{u}) : WithTop Ordinal.{u}) :=
    loewyLength_le_iff.2 htop
  have hnle : ¬ loewyLengthLeft R ≤ ((Ordinal.omega0 : Ordinal.{u}) : WithTop Ordinal.{u}) :=
    fun h => hne (loewyLength_le_iff.1 h)
  induction hx : loewyLengthLeft R using WithTop.recTopCoe with
  | top => rw [hx] at hle; exact absurd hle (by simp)
  | coe α =>
    rw [hx] at hle hnle
    have h1 : α ≤ Ordinal.omega0 + 1 := WithTop.coe_le_coe.mp hle
    have h2 : Ordinal.omega0 < α := not_le.mp fun h => hnle (WithTop.coe_le_coe.mpr h)
    have : α = Ordinal.omega0 + 1 :=
      le_antisymm h1 (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h2)
    rw [this]

end Omega

end DartLean
