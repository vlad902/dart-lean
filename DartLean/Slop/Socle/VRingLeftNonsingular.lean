module

public import DartLean.Slop.Socle.VRing
public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_75.Def

@[expose] public section

namespace DartLean

universe u

/-! # A right V-ring is left nonsingular; left Goldie from finite left dimension

Michler & Villamayor, *On rings whose simple modules are injective*, J. Algebra **25** (1973)
185–201, **Corollary 2.2 + Lemma 2.3(b)** (p. 187): if every simple *right* module is injective
then every right ideal is idempotent, and then the **left** singular ideal vanishes.

In this repo's conventions "`R` is a right V-ring" is `P_75.right R`, i.e. `P_75` of `Rᵐᵒᵖ`, and
`IsLeftNonsingular R` is about left annihilators of `R` itself, so the result reads
`P_75.right R → IsLeftNonsingular R`.  No semiprimeness or finiteness is needed.

Combined with `wellFoundedGT_leftAnnihilator_of_isLeftNonsingular` (closed left ideals satisfy
ACC under finite left uniform dimension) this gives the left-hand half of Tuganbaev's
*Max rings and V-rings* 3.2(2): a right V-ring of finite left uniform dimension is left Goldie
(`P_86_left_of_P_75_right_of_P_85_left`).  The argument does **not** go through Baccella's
*On flat factor rings and fully right idempotent rings* (1980) Lemma 4.3, which is the step the
right-hand half needs. That lemma is false (`not_baccella1980_lemma43`), and so is the right-hand
half (`not_tuganbaev2003_3_2_2`, `Slop/Counterexamples/Baccella1980Thm45.lean`; see
`docs/errata.md`). -/

variable {R : Type u} [Ring R]

/-- **Michler–Villamayor Lemma 2.3(b)** (right V ⟹ left nonsingular).

If `l(x)` is essential, apply idempotence of the two-sided ideal `Z_l(R)` in `Rᵐᵒᵖ`
(`exists_mem_mul_self_of_vRing`) to get `x = x * z` with `z ∈ Z_l(R)`.  Then `R x ∩ l(z) = 0`
(`v = r x` with `v z = 0` gives `v = r x z = v z = 0`), and `l(z)` is essential, so `R x = 0`. -/
theorem isLeftNonsingular_of_P_75_right (hV : P_75.right R) : IsLeftNonsingular R := by
  intro x hx
  -- The left singular ideal, viewed as a left ideal of `Rᵐᵒᵖ`.
  let I : Ideal Rᵐᵒᵖ :=
    { carrier := {a | IsEssential (leftAnnihilator {a.unop})}
      add_mem' := fun {a b} ha hb => by
        have := (singularIdeal R).add_mem (mem_singularIdeal.mpr ha) (mem_singularIdeal.mpr hb)
        exact mem_singularIdeal.mp (by simpa using this)
      zero_mem' := by
        change IsEssential (leftAnnihilator {(0 : R)})
        rw [leftAnnihilator_singleton_zero]
        exact isEssential_top
      smul_mem' := fun c a ha => by
        change IsEssential (leftAnnihilator {(c * a).unop})
        rw [MulOpposite.unop_mul]
        exact isEssential_leftAnnihilator_mul_right ha c.unop }
  have hI : ∀ a ∈ I, ∀ r : Rᵐᵒᵖ, a * r ∈ I := by
    intro a ha r
    change IsEssential (leftAnnihilator {(a * r).unop})
    rw [MulOpposite.unop_mul]
    exact isEssential_leftAnnihilator_mul ha r.unop
  have hxI : MulOpposite.op x ∈ I := by
    change IsEssential (leftAnnihilator {(MulOpposite.op x).unop})
    simpa using hx
  obtain ⟨u, hu, hxu⟩ := exists_mem_mul_self_of_vRing hV hI hxI
  have hxz : x = x * u.unop := by
    have := congrArg MulOpposite.unop hxu
    simpa using this
  have hz : IsEssential (leftAnnihilator {u.unop}) := hu
  by_contra hx0
  have hspan : Submodule.span R {x} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hx0
  refine hz _ hspan (eq_bot_iff.mpr fun v hv => ?_)
  obtain ⟨hvl, hvs⟩ := Submodule.mem_inf.mp hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvs
  have h0 : r • x * u.unop = 0 := mem_leftAnnihilator_singleton.mp hvl
  rw [smul_eq_mul, mul_assoc, ← hxz] at h0
  simp [smul_eq_mul, h0]

/-- **A right V-ring of finite left uniform dimension is left Goldie** (Tuganbaev, *Max rings
and V-rings*, Handbook of Algebra 3 (2003), 3.2(2), the "left" reading; no semiprimeness
needed). -/
theorem P_86_left_of_P_75_right_of_P_85_left (hV : P_75.right R) (hdim : P_85.left R) :
    P_86.left R :=
  ⟨hdim, wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hdim
    (isLeftNonsingular_of_P_75_right hV)⟩

end DartLean
