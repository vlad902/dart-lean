module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

namespace DartLean

/-! # Semilocality from semicommutativity and co-Hopfianity on opposite sides

For a uniform left ideal `U`, the elements annihilating some nonzero element of `U` form a
completely prime ideal. An essential direct sum of finitely many uniform left ideals yields
a finite cover of the right zero divisors by those ideals. If every nonunit is a right zero
divisor, prime avoidance puts every maximal left ideal among the finitely many ideals in
the cover. A finite intersection of maximal left ideals then gives semilocality.

The proof is this project's own. Camps and Dicks treat the case in which the co-Hopfian condition and finite uniform
dimension are on the same side. -/

namespace SemicommUniform

open DistributiveUniformDim

variable {R : Type*} [Ring R]

private def zeroDivisorsOn (U : Ideal R) : Set R :=
  {a | ∃ x ∈ U, x ≠ 0 ∧ a * x = 0}

private theorem isCP_zeroDivisorsOn (hsc : P_32 R) {U : Ideal R}
    (hU : IsUniformSubmodule U) : IsCP (zeroDivisorsOn U) where
  zero_mem := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.ne_bot
    exact ⟨x, hx, hx0, zero_mul x⟩
  add_mem := by
    rintro a b ⟨x, hx, hx0, hax⟩ ⟨y, hy, hy0, hby⟩
    obtain ⟨r, s, hrs, hrx0⟩ := UDC.exists_common_of_isUniform hU hx hy hx0 hy0
    change r * x = s * y at hrs
    refine ⟨r * x, U.mul_mem_left _ hx, hrx0, ?_⟩
    have ha : a * (r * x) = 0 := by rw [← mul_assoc, hsc _ _ hax]
    have hb : b * (r * x) = 0 := by rw [hrs, ← mul_assoc, hsc _ _ hby]
    rw [add_mul, ha, hb, add_zero]
  mul_left := by
    rintro r a ⟨x, hx, hx0, hax⟩
    exact ⟨x, hx, hx0, by rw [mul_assoc, hax, mul_zero]⟩
  mul_right := by
    rintro a r ⟨x, hx, hx0, hax⟩
    exact ⟨x, hx, hx0, hsc _ _ hax r⟩
  one_not_mem := by
    rintro ⟨x, _, hx0, hx⟩
    exact hx0 (by simpa using hx)
  mem_or_mem := by
    rintro a b ⟨x, hx, hx0, hab⟩
    by_cases hbx : b * x = 0
    · exact Or.inr ⟨x, hx, hx0, hbx⟩
    · exact Or.inl ⟨b * x, U.mul_mem_left _ hx, hbx, by rwa [← mul_assoc]⟩

private theorem exists_cover_of_isUniformSum (hsc : P_32 R) {n : ℕ} {E : Ideal R}
    (hE : IsUniformSum n E) :
    ∃ F : Finset (Set R), F.card ≤ n ∧ (∀ P ∈ F, IsCP P) ∧
      ∀ a ∈ zeroDivisorsOn E, ∃ P ∈ F, a ∈ P := by
  classical
  induction n generalizing E with
  | zero =>
    obtain rfl : E = ⊥ := hE
    refine ⟨∅, by simp, by simp, ?_⟩
    rintro a ⟨x, hx, hx0, _⟩
    exact (hx0 ((Submodule.mem_bot R).mp hx)).elim
  | succ n ih =>
    obtain ⟨U, V, hU, hV, hUV, rfl⟩ := hE
    obtain ⟨F, hcard, hF, hcov⟩ := ih hV
    refine ⟨insert (zeroDivisorsOn U) F, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard),
      ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hP
      · exact isCP_zeroDivisorsOn hsc hU
      · exact hF P hP
    · rintro a ⟨x, hx, hx0, hax⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      have hsum : a * u + a * v = 0 := by simpa only [mul_add] using hax
      have hau : a * u = 0 := by
        apply Submodule.disjoint_def.mp hUV _ (U.smul_mem a hu)
        change a * u ∈ V
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact V.neg_mem (V.smul_mem a hv)
      by_cases hu0 : u = 0
      · obtain ⟨P, hP, haP⟩ := hcov a ⟨v, hv, by simpa [hu0] using hx0,
          by simpa [hau] using hsum⟩
        exact ⟨P, Finset.mem_insert_of_mem hP, haP⟩
      · exact ⟨_, Finset.mem_insert_self _ _, u, hu, hu0, hau⟩

/-- A semicommutative ring of finite left uniform dimension has a cover of its right zero
divisors by at most that many completely prime ideals. -/
theorem exists_cover_right_zeroDivisors (hsc : P_32 R) (h85 : P_85.left R) :
    ∃ F : Finset (Set R), (F.card : ℕ∞) ≤ udim R R ∧ (∀ P ∈ F, IsCP P) ∧
      ∀ a x : R, x ≠ 0 → a * x = 0 → ∃ P ∈ F, a ∈ P := by
  obtain ⟨n, E, hdim, hE, hess⟩ := exists_isUniformSum_udim h85
  obtain ⟨F, hcard, hF, hcov⟩ := exists_cover_of_isUniformSum hsc hE
  refine ⟨F, hdim ▸ ENat.natCast_le_natCast.mpr hcard, hF, ?_⟩
  intro a x hx0 hax
  have hxspan : (Ideal.span {x} : Ideal R) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨y, ⟨hyE, hyspan⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hxspan)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyspan
  exact hcov a ⟨_, hyE, hy0, by rw [← mul_assoc, hsc _ _ hax]⟩

/-- A finite cover of all nonunits by completely prime ideals contains every maximal left ideal. -/
private theorem mem_cover_of_isMaximal (F : Finset (Set R)) (hF : ∀ P ∈ F, IsCP P)
    (hcov : ∀ a : R, ¬ IsUnit a → ∃ P ∈ F, a ∈ P) {M : Ideal R} (hM : M.IsMaximal) :
    (M : Set R) ∈ F := by
  classical
  by_contra hnot
  have hnon : ∀ P ∈ F, ¬ (M : Set R) ⊆ P := by
    intro P hPF hle
    have hP := hF P hPF
    let J : Ideal R :=
      { carrier := P
        zero_mem' := hP.zero_mem
        add_mem' := fun hx hy => hP.add_mem hx hy
        smul_mem' := fun r _ hx => hP.mul_left r hx }
    have hproper : J ≠ ⊤ := fun htop =>
      hP.one_not_mem ((Ideal.eq_top_iff_one J).mp htop)
    have heq : M = J := hM.eq_of_le hproper hle
    exact hnot (heq.symm ▸ (show (J : Set R) ∈ F from hPF))
  obtain ⟨x, hxM, hx⟩ := exists_forall_not_mem M.zero_mem
    (fun _ hu _ hv => M.add_mem hu hv) (fun u _ _ hv => M.mul_mem_left u hv) F hF hnon
  obtain ⟨P, hPF, hxP⟩ := hcov x fun hu => hM.ne_top (M.eq_top_of_isUnit_mem hxM hu)
  exact hx P hPF hxP

/-- The left uniform dimension case uses right co-Hopfianity. -/
theorem P_24_of_P_85_left_of_P_83_right (hsc : P_32 R) (hch : P_83.right R)
    (h85 : P_85.left R) : P_24 R := by
  classical
  obtain ⟨F, -, hF, hcov⟩ := exists_cover_right_zeroDivisors hsc h85
  have hnonunit : ∀ a : R, ¬ IsUnit a → ∃ P ∈ F, a ∈ P := by
    intro a ha
    by_contra h
    apply ha
    apply isUnit_op.mp
    apply hch
    intro x hx
    by_contra hx0
    exact h (hcov a x.unop (fun he => hx0 (MulOpposite.unop_injective he))
      (by simpa using congrArg MulOpposite.unop hx))
  have hfinite : {M : Ideal R | M.IsMaximal}.Finite :=
    (Set.Finite.preimage SetLike.coe_injective.injOn F.finite_toSet).subset
      (fun _ hM => mem_cover_of_isMaximal F hF hnonunit hM)
  let := hfinite.fintype
  let e := Fintype.equivFin {M : Ideal R // M.IsMaximal}
  exact MinInjKasch.P_24_of_finite_maximal (fun i => (e.symm i).val)
    (fun i => (e.symm i).property) (fun x hx => by
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro M hM
      simpa using hx (e ⟨M, hM⟩))

end SemicommUniform

variable {R : Type*} [Ring R]

/-- Finite right uniform dimension and left co-Hopfianity imply semilocality when the ring
is semicommutative. -/
@[dart_ring_theorem]
theorem T_101388 : P_32 R ∧ P_83.left R ∧ P_85.right R → P_24 R := by
  rintro ⟨hsc, hch, h85⟩
  exact (P_24.symmetric_iff R).mpr (SemicommUniform.P_24_of_P_85_left_of_P_83_right
    (R := Rᵐᵒᵖ) (P_32.symmetric hsc) (P_83.well_defined (RingEquiv.opOp R) hch) h85)

/-- The opposite-ring version uses finite left uniform dimension and right co-Hopfianity. -/
theorem T_101388_right : P_32 R ∧ P_83.right R ∧ P_85.left R → P_24 R :=
  fun ⟨hsc, hch, h85⟩ => SemicommUniform.P_24_of_P_85_left_of_P_83_right hsc hch h85

end DartLean
