module

public import DartLean.Slop.Socle.MaxRingSemiArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100468` — for semilocal rings, left quasi-duo ⟺ right quasi-duo

**Citation** (`T_100468/CITE.yaml`): Ayman M. A. Horoub and W. K. Nicholson, *On I-finite left
quasi-duo rings*, International Electronic Journal of Algebra (2022), Theorem 3.12.

**Strengthening.**  The proof shows slightly more than the entry: a semilocal ring whose
`R ⧸ J(R)` is Abelian is quasi-duo on *both* sides (`P_96_left_of_P_24_of_abelianModJ`), and
quasi-duo on either side forces `R ⧸ J(R)` reduced (Yu), hence Abelian.

Proof (left-handed core): let `M` be a maximal left ideal, `x ∈ M`, `r ∈ R`.  `J ⊆ M`, and in
the semisimple ring `S = R ⧸ J` the image `M̄` has a complement `N̄`; write `1 = e + f`,
`e ∈ M̄`, `f ∈ N̄`.  For `m ∈ M̄`, `m f = m - m e ∈ M̄ ⊓ N̄ = 0`, so `m = m e`; in particular `e`
is idempotent, hence central, and `x̄ r̄ = x̄ e r̄ = x̄ r̄ e ∈ M̄`.  Pulling back along `J ⊆ M`
gives `x r ∈ M`. -/

namespace QuasiDuoSemilocal

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Semilocal ∧ `R ⧸ J` Abelian ⟹ left quasi-duo.** -/
theorem P_96_left_of_P_24_of_abelianModJ (h24 : P_24 R) (hab : MaxRingSA.AbelianModJ R) :
    P_96.left R := by
  have hab' := MaxRingSA.P_40_quotient_jacobson_iff.mpr hab
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  intro M hM x hx r
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have : M.IsMaximal := hM
  have hJM : Ring.jacobson R ≤ M := Ring.jacobson_le_of_isMaximal M
  set Mb : Ideal (R ⧸ Ring.jacobson R) := M.map π
  obtain ⟨Nb, hc⟩ := exists_isCompl Mb
  have h1 : (1 : R ⧸ Ring.jacobson R) ∈ Mb ⊔ Nb := by rw [hc.sup_eq_top]; trivial
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  -- every `m ∈ M̄` satisfies `m = m * e`
  have hfix : ∀ m ∈ Mb, m = m * e := by
    intro m hm
    have hmf : m * f ∈ Mb ⊓ Nb := by
      refine ⟨?_, Nb.smul_mem m hf⟩
      have : m * f = m - m * e := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hef, mul_one]
      rw [this]; exact Mb.sub_mem hm (Mb.smul_mem m he)
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hmf
    calc m = m * (e + f) := by rw [hef, mul_one]
      _ = m * e := by rw [mul_add, hmf, add_zero]
  have hidem : IsIdempotentElem e := (hfix e he).symm
  have hxr : π (x * r) ∈ Mb := by
    have hxM : π x ∈ Mb := Ideal.mem_map_of_mem π hx
    rw [map_mul, hfix _ hxM, mul_assoc, hab' e hidem, ← mul_assoc]
    exact Mb.smul_mem _ he
  obtain ⟨m, hm, hmeq⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hxr
  have hdiff : x * r - m ∈ Ring.jacobson R := Ideal.Quotient.eq.mp hmeq.symm
  have := M.add_mem (hJM hdiff) hm
  rwa [sub_add_cancel] at this

/-- Left-handed half: semilocal ∧ left quasi-duo ⟹ right quasi-duo. -/
theorem P_96_right_of_P_24_of_P_96_left (h24 : P_24 R) (hqd : P_96.left R) : P_96.right R :=
  P_96_left_of_P_24_of_abelianModJ (R := Rᵐᵒᵖ) (P_24.symmetric h24)
    (MaxRingSA.abelianModJ_op_iff.mpr
      (MaxRingSA.abelianModJ_of_reducedModJ (MaxRingSA.reducedModJ_of_P_96_left hqd)))

/-- Mirror: semilocal ∧ right quasi-duo ⟹ left quasi-duo. -/
theorem P_96_left_of_P_24_of_P_96_right (h24 : P_24 R) (hqd : P_96.right R) : P_96.left R :=
  P_96_left_of_P_24_of_abelianModJ h24
    (MaxRingSA.abelianModJ_of_reducedModJ (MaxRingSA.reducedModJ_of_P_96_right hqd))

end QuasiDuoSemilocal

/-- **T_100468**: a semilocal ring is left quasi-duo iff it is right quasi-duo. -/
@[dart_ring_theorem]
theorem T_100468 {R : Type u} [Ring R] :
    P_24 R ∧ P_96.left R ↔ P_24 R ∧ P_96.right R :=
  and_congr_right_iff.mpr fun h24 => ⟨QuasiDuoSemilocal.P_96_right_of_P_24_of_P_96_left h24,
    QuasiDuoSemilocal.P_96_left_of_P_24_of_P_96_right h24⟩

end DartLean
