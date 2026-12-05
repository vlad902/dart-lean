module

public import DartLean.Slop.Rings.R_102239.Eventual
public import DartLean.Slop.Rings.R_102239.Series
public import DartLean.Slop.Rings.R_102239.Idealization
public import DartLean.Slop.Rings.R_102239.Quotient

@[expose] public section

/-! # The finite-support extension of the shifted Björk ring -/

namespace DartLean

namespace R102239

open R102239Coeff
open DartLean.R102239.Quotient (B pair)

noncomputable section

def trivialPlace : Place :=
  ⟨⊤, by rw [ValuationSubring.toSubring_top]; exact le_top⟩

instance : Nonempty Place := ⟨trivialPlace⟩

abbrev D := tail

abbrev V (W : Place) := Series.V σ W.val

abbrev Coord (W : Place) := Idealization.C (V W)

abbrev scalar : K →+* Series.Q σ := Series.scalar σ
abbrev uniformizer := Series.t σ

theorem uniformizer_ne_zero : uniformizer ≠ 0 := Series.t_ne_zero σ

def coeff (W : Place) : D →+* V W where
  toFun a := ⟨scalar (a : K), (Series.scalar_mem_V σ W.val _).mpr (W.property a.property)⟩
  map_zero' := Subtype.ext (map_zero scalar)
  map_one' := Subtype.ext (map_one scalar)
  map_add' a b := Subtype.ext (map_add scalar (a : K) (b : K))
  map_mul' a b := Subtype.ext (map_mul scalar (a : K) (b : K))

theorem coeff_injective (W : Place) : Function.Injective (coeff W) :=
  fun _ _ h => Subtype.ext (Series.scalar_injective σ (congrArg Subtype.val h))

def radicalRep (b : D) : Series.Q σ := scalar (b : K) * uniformizer⁻¹

@[simp] theorem radicalRep_zero : radicalRep 0 = 0 := by simp [radicalRep]

theorem radicalRep_add (a b : D) : radicalRep (a + b) = radicalRep a + radicalRep b := by
  change scalar ((a : K) + (b : K)) * _ = _
  rw [map_add, add_mul]
  rfl

theorem inv_uniformizer_mul_scalar (a : K) :
    uniformizer⁻¹ * scalar a = scalar (σ a) * uniformizer⁻¹ := by
  apply mul_left_cancel₀ uniformizer_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ uniformizer_ne_zero, one_mul, ← mul_assoc,
    ← Series.scalar_mul_t σ, mul_assoc, mul_inv_cancel₀ uniformizer_ne_zero, mul_one]

theorem radicalRep_mul_scalar (a b : D) :
    radicalRep a * scalar (b : K) = radicalRep (a * Quotient.shift b) := by
  unfold radicalRep
  rw [mul_assoc, inv_uniformizer_mul_scalar, ← mul_assoc, ← map_mul]
  rfl

theorem scalar_mul_radicalRep (a b : D) :
    scalar (a : K) * radicalRep b = radicalRep (a * b) := by
  unfold radicalRep
  rw [← mul_assoc, ← map_mul]
  rfl

def coordinateMap (W : Place) : B →+* Coord W where
  toFun b := Idealization.pair (V W) (coeff W (Quotient.fst b)) (radicalRep (Quotient.snd b))
  map_zero' := by
    change Idealization.pair (V W) (coeff W 0) (radicalRep 0) = 0
    simp
  map_one' := by
    change Idealization.pair (V W) (coeff W 1) (radicalRep 0) = 1
    rw [map_one, radicalRep_zero]
    rfl
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := Quotient.pair_surjective x
    obtain ⟨c, d, rfl⟩ := Quotient.pair_surjective y
    rw [Quotient.pair_add]
    apply TrivSqZeroExt.ext
    · exact map_add (coeff W) a c
    · change Idealization.cls (V W) (radicalRep (b + d)) =
        Idealization.cls (V W) (radicalRep b) + Idealization.cls (V W) (radicalRep d)
      rw [radicalRep_add, Idealization.cls_add]
  map_mul' x y := by
    obtain ⟨a, b, rfl⟩ := Quotient.pair_surjective x
    obtain ⟨c, d, rfl⟩ := Quotient.pair_surjective y
    rw [Quotient.pair_mul, Idealization.pair_mul]
    change Idealization.pair (V W) (coeff W (a * c))
      (radicalRep (a * d + b * Quotient.shift c)) =
      Idealization.pair (V W) (coeff W a * coeff W c)
        (scalar (a : K) * radicalRep d + radicalRep b * scalar (c : K))
    rw [map_mul, radicalRep_add, radicalRep_mul_scalar, scalar_mul_radicalRep]

@[simp] theorem coordinateMap_pair (W : Place) (a b : D) :
    coordinateMap W (pair a b) = Idealization.pair (V W) (coeff W a) (radicalRep b) := rfl

theorem coordinateMap_injective (W : Place) : Function.Injective (coordinateMap W) := by
  apply (injective_iff_map_eq_zero (coordinateMap W)).mpr
  intro b hb
  obtain ⟨a, h, rfl⟩ := Quotient.pair_surjective b
  rw [coordinateMap_pair] at hb
  have ha : a = 0 :=
    coeff_injective W ((congrArg TrivSqZeroExt.fst hb).trans (map_zero (coeff W)).symm)
  have he : h = 0 := by
    by_contra hn
    have hh : radicalRep h ∈ V W :=
      (Idealization.cls_eq_zero _ _).mp (congrArg TrivSqZeroExt.snd hb)
    exact Series.scalar_mul_inv_t_notMem σ W.val
      (show (h : K) ≠ 0 from fun h0 => hn (Subtype.ext h0)) hh
  subst a h
  rfl

end

end R102239

/-- The diagonal copy of the shifted Björk ring with finitely many coordinate edits. -/
noncomputable abbrev R_102239 := R102239.eventual R102239.coordinateMap

end DartLean
