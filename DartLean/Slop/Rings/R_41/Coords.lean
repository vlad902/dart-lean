module

public import DartLean.Slop.Rings.R_41.Def

@[expose] public section

namespace DartLean

/-! # Coordinate toolkit for `RING_000041`

Quantifiers over `R_41` become quantifiers over its five `F₂`-coordinates, and equalities of
`mk`-terms become coordinatewise equalities, so that statements about the `32`-element ring reduce
to closed propositions over `ZMod 2` decidable by `decide`. -/

namespace R_41

theorem mk_eq_mk_iff {a b c d e a' b' c' d' e' : ZMod 2} :
    mk a b c d e = mk a' b' c' d' e' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' :=
  ⟨mk_injective, by rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl⟩

theorem mk_eq_zero_iff' {a b c d e : ZMod 2} :
    mk a b c d e = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  rw [← mk_zero, mk_eq_mk_iff]

theorem forall_iff {P : R_41 → Prop} :
    (∀ x, P x) ↔ ∀ a b c d e, P (mk a b c d e) :=
  ⟨fun h _ _ _ _ _ => h _, fun h x => by
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x; exact h _ _ _ _ _⟩

theorem exists_iff {P : R_41 → Prop} :
    (∃ x, P x) ↔ ∃ a b c d e, P (mk a b c d e) :=
  ⟨fun ⟨x, hx⟩ => by obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x; exact ⟨_, _, _, _, _, hx⟩,
    fun ⟨_, _, _, _, _, h⟩ => ⟨_, h⟩⟩

/-- The center of `R_41` is `{mk a b 0 0 a}`. -/
theorem mem_center_iff (x : R_41) :
    x ∈ Set.center R_41 ↔ ∃ a b, x = mk a b 0 0 a := by
  obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
  rw [Semigroup.mem_center_iff, forall_iff]
  simp only [mk_mul_mk, mk_eq_mk_iff]
  revert a b c d e
  decide

theorem center_eq :
    Set.center R_41 = Set.range (fun p : ZMod 2 × ZMod 2 => mk p.1 p.2 0 0 p.1) := by
  ext x
  rw [mem_center_iff]
  exact ⟨fun ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h.symm⟩⟩

/-- The coordinate at matrix position `(i, j)`, as an additive map `R_41 →+ 𝔽₂`. -/
def coord (i j : Fin 4) : R_41 →+ ZMod 2 where
  toFun x := x.val i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coord_mk_00 (a b c d e : ZMod 2) : coord 0 0 (mk a b c d e) = a := rfl
@[simp] theorem coord_mk_02 (a b c d e : ZMod 2) : coord 0 2 (mk a b c d e) = b := rfl
@[simp] theorem coord_mk_03 (a b c d e : ZMod 2) : coord 0 3 (mk a b c d e) = c := rfl
@[simp] theorem coord_mk_13 (a b c d e : ZMod 2) : coord 1 3 (mk a b c d e) = d := rfl
@[simp] theorem coord_mk_33 (a b c d e : ZMod 2) : coord 3 3 (mk a b c d e) = e := rfl

theorem eq_mk_coord (x : R_41) :
    x = mk (coord 0 0 x) (coord 0 2 x) (coord 0 3 x) (coord 1 3 x) (coord 3 3 x) := by
  obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
  rfl

end R_41

end DartLean
