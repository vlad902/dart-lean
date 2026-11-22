module

public import DartLean.Slop.RingProperties.P_18.Def

@[expose] public section

namespace DartLean

universe u

namespace P18

/-! # A commutative quasi-Frobenius ring is Frobenius

Over a *commutative* ring DART's `PROP_000018` ("Frobenius") and `PROP_000019`
("quasi-Frobenius") coincide: the extra conjunct of `P_18`, an isomorphism
`soc(R) ≅ R ⧸ J(R)` of `R`-modules, comes for free.  (Nakayama, *On Frobeniusean algebras II*,
Ann. of Math. **42** (1941) 1–21; Lam, *Lectures on Modules and Rings*, GTM **189**, §16, esp.
(16.14) — the Nakayama permutation is trivial in the commutative case; Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP Tracts **158**, §1.)

**The textbook route** decomposes the (Artinian, by Faith + Hopkins–Levitzki) ring as a finite
product of Artinian local rings, shows each local factor has *simple* socle, identifies that
socle with the residue field and multiplies back up.  The proof below avoids the decomposition,
the local factors and the multiplicity bookkeeping entirely.  The isomorphism
`R ⧸ J ≅ soc(R)` is the same thing as a **single element `x`** with

* `ann(x) = J`  (injectivity), and
* `R x = soc(R)`  (surjectivity),

and the second follows from the first by the double-annihilator duality of a quasi-Frobenius ring
(`ann(ann(L)) = L`, `P19.mem_of_forall_mul_eq_zero`) applied to `L = R x`, since
`soc(R) = ann(J)`.  So everything is in producing `x`, and that is a two-line trick:

> Choose `x ∈ soc(R)` with `ann(x)` **minimal** among the annihilators of socle elements (DCC).
> Then `ann(x) = J`.

Indeed `ann(x) ⊇ J` always.  If the containment were strict, some maximal ideal `m` would fail to
contain `ann(x)`; the Kasch condition of a quasi-Frobenius ring
(`P19.exists_ne_zero_forall_mul_eq_zero`) supplies `y ≠ 0` with `m y = 0`, so `ann(y) = m` and
`y ∈ ann(J) = soc(R)`.  Because `ann(x) + m = R`, writing `1 = u + v` with `u x = 0`, `v ∈ m`
gives `R x ∩ R y = 0`, whence `ann(x + y) = ann(x) ∩ m`, which is *strictly* smaller than `ann(x)`
— contradicting minimality.  No local decomposition, no CRT, no length count. -/

variable {A : Type u} [CommRing A]

/-- **The socle of a commutative quasi-Frobenius ring is cyclic, with annihilator `J`.**

There is a single `x ∈ soc(A)` with `ann(x) = J(A)` and `A x = soc(A)`; equivalently
`soc(A) ≅ A ⧸ J(A)`.  See the module docstring for the argument (a minimal-annihilator choice
plus the Kasch condition, then the double-annihilator duality). -/
theorem exists_socle_generator (hn : IsNoetherianRing A) (hinj : Module.Injective A A) :
    ∃ x : A, leftAnnihilator {x} = Ring.jacobson A ∧ Ideal.span {x} = Ring.socle A := by
  classical
  have hnr : IsNoetherianRing A := hn
  have hsemi : IsSemiprimaryRing A := P19.isSemiprimaryRing_of_injective hn hinj
  have hart : IsArtinianRing A := P19.isArtinianRing_of_isSemiprimaryRing hn
  have kasch : ∀ m : Ideal A, m.IsMaximal → ∃ c : A, c ≠ 0 ∧ ∀ z ∈ m, z * c = 0 :=
    P19.exists_ne_zero_forall_mul_eq_zero hinj
  -- `soc(A) = ann(J)`, available because `A ⧸ J` is semisimple (`A` is semiprimary).
  have hsoc : Ring.socle A = rightAnnihilatorIdeal (Ring.jacobson A) :=
    socle_eq_rightAnnihilatorIdeal_jacobson A
  -- Choose a socle element with minimal annihilator.
  obtain ⟨I₀, hI₀, hmin⟩ :=
    IsArtinian.set_has_minimal (R := A) (M := A)
      {I : Ideal A | ∃ z ∈ Ring.socle A, I = leftAnnihilator {z}}
      ⟨leftAnnihilator {(0 : A)}, 0, Submodule.zero_mem _, rfl⟩
  obtain ⟨x, hxsoc, rfl⟩ := hI₀
  -- `J ≤ ann(x)`, since the radical kills the socle.
  have hJx : Ring.jacobson A ≤ leftAnnihilator {x} := fun j hj =>
    mem_leftAnnihilator_singleton.mpr (jacobson_mul_socle_eq_zero hj hxsoc)
  -- **`ann(x) = J`.**
  have hxJ : leftAnnihilator {x} = Ring.jacobson A := by
    refine le_antisymm (fun a ha => ?_) hJx
    by_contra haJ
    -- `a ∉ J`, so some maximal ideal `m` misses `a`, hence misses `ann(x)`.
    obtain ⟨m, hm, ham⟩ : ∃ m : Ideal A, m.IsMaximal ∧ a ∉ m := by
      by_contra hcon
      push Not at hcon
      exact haJ (by
        rw [Ring.jacobson_eq_sInf_isMaximal]
        exact Submodule.mem_sInf.mpr fun p hp => hcon p hp)
    have : m.IsMaximal := hm
    -- The Kasch condition: a nonzero `y` killed by `m`, necessarily with `ann(y) = m`.
    obtain ⟨y, hy0, hym⟩ := kasch m hm
    have hannY : leftAnnihilator {y} = m := by
      refine (hm.eq_of_le ?_ fun z hz => mem_leftAnnihilator_singleton.mpr (hym z hz)).symm
      intro htop
      have h1 : (1 : A) ∈ leftAnnihilator {y} := by rw [htop]; exact Submodule.mem_top
      exact hy0 (by simpa using mem_leftAnnihilator_singleton.mp h1)
    -- `y` lies in the socle, since `J ≤ m` kills it.
    have hysoc : y ∈ Ring.socle A := by
      rw [hsoc, mem_rightAnnihilatorIdeal]
      exact fun j hj => hym j (Ring.jacobson_le_of_isMaximal m hj)
    -- `ann(x) + m = A`, because `m` is maximal and does not contain `ann(x)`.
    have hsup : leftAnnihilator {x} ⊔ m = ⊤ := by
      by_contra hne
      have heq : m = leftAnnihilator {x} ⊔ m := hm.eq_of_le hne le_sup_right
      exact ham (by rw [heq]; exact Submodule.mem_sup_left ha)
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Submodule.mem_sup.mp (show (1 : A) ∈ leftAnnihilator {x} ⊔ m by
        rw [hsup]; exact Submodule.mem_top)
    -- `A x ⊓ A y = 0`, so annihilating `x + y` annihilates each of `x` and `y` separately.
    have hkey : ∀ b : A, b * (x + y) = 0 → b * x = 0 ∧ b * y = 0 := by
      intro b hb
      have hux : u * x = 0 := mem_leftAnnihilator_singleton.mp hu
      have hvy : v * y = 0 := hym v hv
      have hxy : b * x = -(b * y) := by rw [mul_add] at hb; linear_combination hb
      have hbx : b * x = 0 := by
        have h1 : b * x = u * (b * x) + v * (b * x) := by
          rw [← add_mul, huv, one_mul]
        have h2 : u * (b * x) = 0 := by
          rw [show u * (b * x) = b * (u * x) by ring, hux, mul_zero]
        have h3 : v * (b * x) = 0 := by
          rw [hxy, show v * -(b * y) = -(b * (v * y)) by ring, hvy, mul_zero, neg_zero]
        rw [h1, h2, h3, add_zero]
      exact ⟨hbx, by rw [mul_add, hbx, zero_add] at hb; exact hb⟩
    -- `ann(x + y) < ann(x)` contradicts minimality.
    refine hmin (leftAnnihilator {x + y}) ⟨x + y, Submodule.add_mem _ hxsoc hysoc, rfl⟩ ?_
    refine lt_of_le_of_ne (fun b hb =>
      mem_leftAnnihilator_singleton.mpr (hkey b (mem_leftAnnihilator_singleton.mp hb)).1) ?_
    intro heq
    have hmem : a ∈ leftAnnihilator {x + y} := by rw [heq]; exact ha
    have hax : a * x = 0 := mem_leftAnnihilator_singleton.mp ha
    have hay : a * y = 0 := by
      have := mem_leftAnnihilator_singleton.mp hmem
      rw [mul_add, hax, zero_add] at this
      exact this
    exact ham (by rw [← hannY]; exact mem_leftAnnihilator_singleton.mpr hay)
  refine ⟨x, hxJ, le_antisymm ?_ fun b hb => ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hxsoc
  · -- `soc(A) = ann(J) = ann(ann(x)) = A x`, by the double-annihilator duality.
    refine P19.mem_of_forall_mul_eq_zero hinj kasch (L := Ideal.span {x}) fun c hc => ?_
    have hcx : c * x = 0 := by
      rw [mul_comm]
      exact hc x (Ideal.subset_span rfl)
    have hcJ : c ∈ Ring.jacobson A := by
      rw [← hxJ]
      exact mem_leftAnnihilator_singleton.mpr hcx
    rw [mul_comm]
    exact jacobson_mul_socle_eq_zero hcJ hb

/-- **A commutative quasi-Frobenius ring is Frobenius**: `P_19 A → P_18 A` for commutative `A`.

The quasi-Frobenius conjunct of `P_18` is the hypothesis itself; the socle conjunct is
`exists_socle_generator`, turned into a module isomorphism by the first isomorphism theorem
applied to `a ↦ a x` — its kernel is `ann(x) = J(A)` and its range is `A x = soc(A)`. -/
theorem P_18_of_P_19_of_commRing (h : P_19 A) : P_18 A := by
  obtain ⟨hn, hinj⟩ := h
  refine ⟨⟨hn, hinj⟩, ?_⟩
  obtain ⟨x, hann, hspan⟩ := exists_socle_generator hn hinj
  set f : A →ₗ[A] A := LinearMap.toSpanSingleton A A x with hf
  have hkerf : LinearMap.ker f = Ring.jacobson A := by
    rw [← hann]
    ext a
    simp [hf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hrangef : LinearMap.range f = Ring.socle A := by
    rw [← hspan]
    ext b
    simp [hf, LinearMap.mem_range, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      Ideal.mem_span_singleton', eq_comm]
  exact ⟨(hkerf ▸ (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofEq _ _ hrangef)).symm⟩

end P18

end DartLean
