module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_72.Def
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.Rings.R_72.Subsets
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def

@[expose] public section

/-! # `R_72`: ring-property facts

Proofs of `P_m` facts about `R_72` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `PROP_000018` (Frobenius) FAILS for `RING_000072`

DART records `RING_000072 × PROP_000018` as **lacks**, citing Lam, *Lectures on Modules and
Rings*, p. 429 — Nakayama's quasi-Frobenius ring that is not Frobenius.

`P_18 R` is `P_19 R ∧ Nonempty (↥(socle R) ≃ₗ[R] R ⧸ J(R))`, so it is enough to refute the second
conjunct, and for `R_72` that is a **counting** argument, needing nothing about quasi-Frobenius
rings:

* `J = J(R_72)` is square-zero (`J_72_mul_eq_zero`) and equals its own right annihilator
  (`R_72.rAnn_jacobson_eq`), so `soc(_R R_72) = r(J) = J` — a `4`-parameter set, `|J| = 16`.
* the two block surjections `φ_72 : R_72 ↠ M₂(𝔽₂)` and `ψ_72 : R_72 ↠ 𝔽₂` have common kernel `J`,
  so `R_72 ⧸ J ≅ M₂(𝔽₂) × 𝔽₂` and `|R_72 ⧸ J| = 32`.

`16 ≠ 32`, so there is no bijection `soc(R_72) ≃ R_72 ⧸ J`, let alone a linear one.  (This is the
Nakayama-permutation obstruction in disguise: `soc(R_72) ≅ S₁ ⊕ S₂ ⊕ S₂` while
`R_72 ⧸ J ≅ S₁ ⊕ S₁ ⊕ S₂`, the multiplicities being exchanged by the permutation.) -/

namespace R_72

theorem e72_eq_zero_iff {a b c d p q r s t : ZMod 2} :
    e72 a b c d p q r s t = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have h' : m72 a b c d p q r s t = 0 := congrArg Subtype.val h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [m72] using congrFun (congrFun h' 0) 0
    · simpa [m72] using congrFun (congrFun h' 0) 1
    · simpa [m72] using congrFun (congrFun h' 1) 0
    · simpa [m72] using congrFun (congrFun h' 1) 1
    · simpa [m72] using congrFun (congrFun h' 0) 2
    · simpa [m72] using congrFun (congrFun h' 1) 2
    · simpa [m72] using congrFun (congrFun h' 2) 2
    · simpa [m72] using congrFun (congrFun h' 3) 4
    · simpa [m72] using congrFun (congrFun h' 3) 5
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact e72_zero.symm

theorem mem_jacobson_iff' {x : R_72} : x ∈ Ring.jacobson R_72 ↔ x ∈ J_72 := by
  rw [← SetLike.mem_coe, R_72_jacobson_eq]

/-- The four generators of `J = J(R_72)` used below. -/
theorem gen_p_mem : e72 0 0 0 0 1 0 0 0 0 ∈ Ring.jacobson R_72 :=
  mem_jacobson_iff'.mpr ⟨1, 0, 0, 0, rfl⟩

theorem gen_s_mem : e72 0 0 0 0 0 0 0 1 0 ∈ Ring.jacobson R_72 :=
  mem_jacobson_iff'.mpr ⟨0, 0, 1, 0, rfl⟩

theorem gen_t_mem : e72 0 0 0 0 0 0 0 0 1 ∈ Ring.jacobson R_72 :=
  mem_jacobson_iff'.mpr ⟨0, 0, 0, 1, rfl⟩

/-- **`r(J) = J`** for `RING_000072`.  `⊇` is `J² = 0`; `⊆` reads off the three test elements
`p = 1`, `s = 1`, `t = 1`, which detect `r`, `(a, b)` and `(c, d)` respectively. -/
theorem rAnn_jacobson_eq :
    rightAnnihilatorIdeal (Ring.jacobson R_72) = Ring.jacobson R_72 := by
  refine le_antisymm (fun x hx => ?_) (fun x hx j hj => ?_)
  · obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    have h1 := hx _ gen_p_mem
    have h2 := hx _ gen_s_mem
    have h3 := hx _ gen_t_mem
    rw [e72_mul_e72] at h1 h2 h3
    obtain ⟨-, -, -, -, hr, -, -, -, -⟩ := e72_eq_zero_iff.mp h1
    obtain ⟨-, -, -, -, -, -, -, ha, hb⟩ := e72_eq_zero_iff.mp h2
    obtain ⟨-, -, -, -, -, -, -, hc, hd⟩ := e72_eq_zero_iff.mp h3
    refine mem_jacobson_iff'.mpr ⟨p, q, s, t, ?_⟩
    have ha' : a = 0 := by simpa using ha
    have hb' : b = 0 := by simpa using hb
    have hc' : c = 0 := by simpa using hc
    have hd' : d = 0 := by simpa using hd
    have hr' : r = 0 := by simpa using hr
    rw [ha', hb', hc', hd', hr']
  · exact J_72_mul_eq_zero (mem_jacobson_iff'.mp hj) (mem_jacobson_iff'.mp hx)

instance : IsArtinianRing R_72 := isArtinian_of_finite

instance : IsSemisimpleRing (R_72 ⧸ Ring.jacobson R_72) :=
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R_72)

/-- **`soc(_R R_72) = J(R_72)`.** -/
theorem socle_eq_jacobson : Ring.socle R_72 = Ring.jacobson R_72 := by
  rw [socle_eq_rightAnnihilatorIdeal_jacobson, rAnn_jacobson_eq]

/-! ### `|J| = 16` -/

/-- The four free parameters of `J`. -/
noncomputable def jacEquiv : (Fin 4 → ZMod 2) ≃ ↥(Ring.jacobson R_72) :=
  Equiv.ofBijective
    (fun v => ⟨e72 0 0 0 0 (v 0) (v 1) 0 (v 2) (v 3),
      mem_jacobson_iff'.mpr ⟨v 0, v 1, v 2, v 3, rfl⟩⟩)
    ⟨by
      intro v w h
      have h' : e72 0 0 0 0 (v 0) (v 1) 0 (v 2) (v 3)
          = e72 0 0 0 0 (w 0) (w 1) 0 (w 2) (w 3) := congrArg Subtype.val h
      have hm : m72 0 0 0 0 (v 0) (v 1) 0 (v 2) (v 3)
          = m72 0 0 0 0 (w 0) (w 1) 0 (w 2) (w 3) := congrArg Subtype.val h'
      funext i
      fin_cases i
      · simpa [m72] using congrFun (congrFun hm 0) 2
      · simpa [m72] using congrFun (congrFun hm 1) 2
      · simpa [m72] using congrFun (congrFun hm 3) 4
      · simpa [m72] using congrFun (congrFun hm 3) 5,
     by
      rintro ⟨x, hx⟩
      obtain ⟨p, q, s, t, rfl⟩ := mem_jacobson_iff'.mp hx
      exact ⟨![p, q, s, t], rfl⟩⟩

theorem jacobson_card : Nat.card ↥(Ring.jacobson R_72) = 16 := by
  rw [← Nat.card_eq_of_bijective _ jacEquiv.bijective]
  simp

/-! ### `|R_72 ⧸ J| = 32` -/

/-- The two block quotients bundled: `R_72 ↠ M₂(𝔽₂) × 𝔽₂`. -/
def Φ_72 : R_72 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2 := φ_72.prod ψ_72

theorem Φ_72_surjective : Function.Surjective Φ_72 := by
  rintro ⟨A, r⟩
  refine ⟨e72 (A 0 0) (A 0 1) (A 1 0) (A 1 1) 0 0 r 0 0, ?_⟩
  refine Prod.ext ?_ ?_
  · change φ_72 _ = A
    rw [φ_72_e72]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · change ψ_72 _ = r
    rw [ψ_72_e72]

theorem ker_Φ_72 : RingHom.ker Φ_72 = Ring.jacobson R_72 := by
  ext x
  rw [RingHom.mem_ker, mem_jacobson_iff', mem_J_72_iff]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2

theorem quotient_card : Nat.card (R_72 ⧸ Ring.jacobson R_72) = 32 := by
  have he : (R_72 ⧸ RingHom.ker Φ_72) ≃+* (Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2) :=
    RingHom.quotientKerEquivOfSurjective Φ_72_surjective
  have hc : Nat.card (R_72 ⧸ RingHom.ker Φ_72)
      = Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2) := Nat.card_congr he.toEquiv
  rw [ker_Φ_72] at hc
  rw [hc]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]
  decide

end R_72

/-- **`PROP_000018` (Frobenius) FAILS for `RING_000072`.** -/
@[dart_ring_property]
theorem not_P_18_R_72 : ¬ P_18 R_72 := by
  rintro ⟨-, ⟨e⟩⟩
  have hcard : Nat.card ↥(Ring.socle R_72) = Nat.card (R_72 ⧸ Ring.jacobson R_72) :=
    Nat.card_congr e.toEquiv
  rw [R_72.socle_eq_jacobson, R_72.jacobson_card, R_72.quotient_card] at hcard
  exact absurd hcard (by decide)

/-- The socle of `R_72` is its Jacobson radical `J_72` (`R_72.socle_eq_jacobson`). -/
@[dart_ring_fact]
theorem R_72_socle_eq : (Ring.socle R_72 : Set R_72) = J_72 := by
  rw [R_72.socle_eq_jacobson]
  exact R_72_jacobson_eq

end

section

/-- DART records `PROP_000043` (finite) as **true** for `RING_000072`: it is a subring of
`M₆(𝔽₂)`, and has exactly `512` elements (`R_72_natCard_eq`). -/
@[dart_ring_property]
theorem P_43_R_72 : P_43 R_72 := inferInstanceAs (Finite R_72)

end

section

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_000072`, deduced
there from quasi-Frobenius.  Here it is immediate: the ring is finite (`P_43`), and a finite
ring is left Artinian. -/
@[dart_ring_property]
theorem P_63_left_R_72 : P_63.left R_72 := inferInstanceAs (IsArtinianRing R_72)

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_72ᵐᵒᵖ` is finite too. -/
@[dart_ring_property]
theorem P_63_right_R_72 : P_63.right R_72 := by
  have : Finite R_72ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact inferInstanceAs (IsArtinianRing R_72ᵐᵒᵖ)

end

section

/-- The involution of `RING_000072`: `(A, r, u, v) ↦ (Aᵀ, r, vᵀ, uᵀ)`, i.e. in the coordinates of
`e72` it transposes the `a b c d` block and swaps `(p, q)` with `(s, t)`. -/
private def star72 (x : R_72) : R_72 :=
  e72 (x.val 0 0) (x.val 1 0) (x.val 0 1) (x.val 1 1) (x.val 3 4) (x.val 3 5) (x.val 2 2) (x.val 0 2) (x.val 1 2)

private theorem star72_e72 (a b c d p q r s t : ZMod 2) :
    star72 (e72 a b c d p q r s t) = e72 a c b d s t r p q := by
  simp [star72, e72, m72]

/-- `RING_000072` is involutive: `(A, r, u, v) ↦ (Aᵀ, r, vᵀ, uᵀ)` is an additive involutive
anti-automorphism. -/
@[dart_ring_property]
theorem P_163_R_72 : P_163 R_72 := by
  let : Star R_72 := ⟨star72⟩
  have hinv : Function.Involutive (star : R_72 → R_72) := fun x => by
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    change star72 (star72 _) = _
    rw [star72_e72, star72_e72]
  let : InvolutiveStar R_72 := ⟨hinv⟩
  have hmul : ∀ x y : R_72, star (x * y) = star y * star x := fun x y => by
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    obtain ⟨a', b', c', d', p', q', r', s', t', rfl⟩ := e72_surjective y
    change star72 (e72 _ _ _ _ _ _ _ _ _ * e72 _ _ _ _ _ _ _ _ _) =
      star72 (e72 _ _ _ _ _ _ _ _ _) * star72 (e72 _ _ _ _ _ _ _ _ _)
    rw [e72_mul_e72, star72_e72, star72_e72, star72_e72, e72_mul_e72]
    congr 1 <;> ring
  let : StarMul R_72 := ⟨hmul⟩
  have hadd : ∀ x y : R_72, star (x + y) = star x + star y := fun x y => by
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    obtain ⟨a', b', c', d', p', q', r', s', t', rfl⟩ := e72_surjective y
    change star72 (e72 _ _ _ _ _ _ _ _ _ + e72 _ _ _ _ _ _ _ _ _) =
      star72 (e72 _ _ _ _ _ _ _ _ _) + star72 (e72 _ _ _ _ _ _ _ _ _)
    rw [e72_add, star72_e72, star72_e72, star72_e72, e72_add]
  exact ⟨{ star_add := hadd }⟩

end

end DartLean
