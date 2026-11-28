module

public import DartLean.Slop.Distributive.SerialOre
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.RingTheorems.T_100445
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.Localization.MaximalQuotientRingNonsingular
public import DartLean.Slop.Localization.GoldieQuotient

@[expose] public section

/-! # One-sided serial rings and Ore reversal

The left singular ideal detects cancellation on each uniserial source column. This gives
absorption by regular elements and a left serial decomposition of the right fractions.
Comparison after clearing a right denominator gives a left partial inverse for each entry
that needs one. The semisimple quotient of the right fractions supplies partial units in
the original ring, which lets us assemble these inverses into a regular left denominator.
-/

namespace DartLean
namespace SerialOreReversal

universe u

variable {R : Type u} [Ring R]

/-- A Peirce entry with a nonzero kernel on its uniserial source column is singular. -/
theorem mem_singularIdeal_of_column_kernel {e p k : R} (he : IsIdempotentElem e)
    (hcu : NoethSerial.CU e) (hp : e * p = p) (hk : k * e = k) (hk0 : k ≠ 0)
    (hkp : k * p = 0) : p ∈ singularIdeal R := by
  apply mem_singularIdeal.mpr
  apply isEssential_of_forall_exists_mul
  intro x hx
  rcases hcu (x * e) k (by rw [mul_assoc, he.eq]) hk with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨1, by simpa using hx, mem_leftAnnihilator_singleton.mpr ?_⟩
    rw [one_mul, ← hp, ← mul_assoc, hr, mul_assoc, hkp, mul_zero]
  · have hk' : r * x * e = k := by simpa only [mul_assoc] using hr.symm
    refine ⟨r, fun h => hk0 (by rw [← hk', h, zero_mul]), mem_leftAnnihilator_singleton.mpr ?_⟩
    rw [← hp, ← mul_assoc, hk', hkp]

/-- Nonsingular entries cancel on their source column. -/
theorem column_cancel_of_not_mem_singularIdeal {e p : R} (he : IsIdempotentElem e)
    (hcu : NoethSerial.CU e) (hp : e * p = p) (hpZ : p ∉ singularIdeal R) :
    ∀ k, k * e = k → k * p = 0 → k = 0 := by
  intro k hk hkp
  by_contra hk0
  exact hpZ (mem_singularIdeal_of_column_kernel he hcu hp hk hk0 hkp)

/-- Right multiplication by a nonsingular entry preserves left annihilators on the source column. -/
theorem leftAnnihilator_mul_eq_of_column {e p a : R} (he : IsIdempotentElem e)
    (hcu : NoethSerial.CU e) (hp : e * p = p) (hpZ : p ∉ singularIdeal R) (ha : a * e = a) :
    leftAnnihilator {a * p} = leftAnnihilator {a} := by
  ext x
  simp only [mem_leftAnnihilator_singleton]
  refine ⟨fun h => column_cancel_of_not_mem_singularIdeal he hcu hp hpZ (x * a)
    (by rw [mul_assoc, ha]) (by rwa [mul_assoc]), fun h => ?_⟩
  rw [← mul_assoc, h, zero_mul]

/-- Cancellation survives reduction modulo the singular ideal. -/
theorem mem_singularIdeal_of_mul_mem_singularIdeal {e p a : R}
    (he : IsIdempotentElem e) (hcu : NoethSerial.CU e) (hp : e * p = p)
    (hpZ : p ∉ singularIdeal R) (ha : a * e = a)
    (hap : a * p ∈ singularIdeal R) : a ∈ singularIdeal R := by
  rw [mem_singularIdeal, leftAnnihilator_mul_eq_of_column he hcu hp hpZ ha] at hap
  exact mem_singularIdeal.mpr hap

/-- A singular idempotent vanishes. -/
theorem eq_zero_of_idem_mem_singularIdeal {e : R} (he : IsIdempotentElem e)
    (heZ : e ∈ singularIdeal R) : e = 0 := by
  by_contra he0
  obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn
    (isEssentialIn_top_iff.mpr (mem_singularIdeal.mp heZ))
    (Submodule.mem_top : e ∈ (⊤ : Submodule R R)) he0
  exact hr0 (by
    rw [mem_leftAnnihilator_singleton] at hr
    simpa only [smul_eq_mul, mul_assoc, he.eq] using hr)

/-- A left serial ring's left singular ideal is contained in the Jacobson radical. -/
theorem singularIdeal_asIdeal_le_jacobson (h77 : P_77.left R) :
    (singularIdeal R).asIdeal ≤ Ring.jacobson R := by
  classical
  obtain ⟨ι, _, e, h, hcu⟩ := NoethSerial.exists_family_left h77
  intro x hx
  have hxe (i : ι) : x * e i ∈ Ring.jacobson R := by
    by_cases hei : e i = 0
    · simp [hei]
    refine SerialHelpers.mem_jacobson_of_cu (h.idem i) (hcu i)
      (by rw [mul_assoc, (h.idem i).eq]) ?_
    intro r hr
    have heZ : e i ∈ singularIdeal R := by
      have hxZ : x ∈ singularIdeal R := TwoSidedIdeal.mem_asIdeal.mp hx
      rw [← hr]
      exact (singularIdeal R).mul_mem_left r _ ((singularIdeal R).mul_mem_right x _ hxZ)
    exact hei (eq_zero_of_idem_mem_singularIdeal (h.idem i) heZ)
  rw [← mul_one x, ← h.complete, Finset.mul_sum]
  exact Submodule.sum_mem _ fun i _ => hxe i

/-- A regular right factor reflects membership in the left singular ideal. -/
theorem mem_singularIdeal_of_mul_regular_right {a s : R} (hs : s ∈ nonZeroDivisors R)
    (h : a * s ∈ singularIdeal R) : a ∈ singularIdeal R := by
  apply mem_singularIdeal.mpr
  refine (mem_singularIdeal.mp h).mono ?_
  intro x hx
  rw [mem_leftAnnihilator_singleton] at hx ⊢
  exact (mem_nonZeroDivisors_iff.mp hs).2 _ (by rwa [mul_assoc])

/-- In finite left uniform dimension, a regular left factor also reflects singularity. -/
theorem mem_singularIdeal_of_mul_regular_left (hdim : HasFiniteUniformDimension R R)
    {a s : R} (hs : s ∈ nonZeroDivisors R) (h : s * a ∈ singularIdeal R) :
    a ∈ singularIdeal R := by
  let f := LinearMap.mulRight R s
  have hs' : ∀ x : R, x * s = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hs).2
  have he := (isEssentialIn_top_iff.mpr (mem_singularIdeal.mp h)).map
    (Goldie.injective_mulRight hs')
  rw [Submodule.map_top] at he
  refine mem_singularIdeal.mpr ((isEssentialIn_top_iff.mp
    (he.trans (isEssentialIn_top_iff.mpr (Goldie.isEssential_range_mulRight hdim hs')))).mono ?_)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [mem_leftAnnihilator_singleton] at hy ⊢
  change (y * s) * a = 0
  rwa [mul_assoc]

/-- Every regular element of a left serial ring has regular image modulo the left singular ideal. -/
theorem map_mem_nonZeroDivisors_singularQuotient (h77 : P_77.left R) {s : R}
    (hs : s ∈ nonZeroDivisors R) :
    Ideal.Quotient.mk (singularIdeal R).asIdeal s ∈
      nonZeroDivisors (R ⧸ (singularIdeal R).asIdeal) := by
  have hdim : HasFiniteUniformDimension R R := P_85_left_of_P_77_left h77
  apply mem_nonZeroDivisors_iff.mpr
  constructor <;> intro x hx <;> obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  · rw [← map_mul] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
      (mem_singularIdeal_of_mul_regular_left hdim hs
        (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))))
  · rw [← map_mul] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
      (mem_singularIdeal_of_mul_regular_right hs
        (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))))

/-- Uniserial columns remain uniserial after a surjective homomorphism. -/
theorem cu_map_of_surjective {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) {e : R} (hcu : NoethSerial.CU e)
    (he : IsIdempotentElem e) : NoethSerial.CU (f e) := by
  intro x y hx hy
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hf y
  have ha' : f (a * e) = x := by rw [map_mul, ha, hx]
  have hb' : f (b * e) = y := by rw [map_mul, hb, hy]
  rcases hcu (a * e) (b * e) (by rw [mul_assoc, he.eq]) (by rw [mul_assoc, he.eq]) with
      ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨f r, by simpa only [map_mul, ha', hb'] using congrArg f hr⟩
  · exact Or.inr ⟨f r, by simpa only [map_mul, ha', hb'] using congrArg f hr⟩

/-- A finite complete family of uniserial columns gives a serial decomposition. -/
theorem serial_of_family {ι : Type u} [Fintype ι] {e : ι → R}
    (h : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i)) :
    P_77.left R := by
  classical
  refine ⟨ι, fun i => Ideal.span {e i}, ?_, ?_, fun i => ?_⟩
  · exact CuntzRegular.iSupIndep_span_of_orthogonal h.idem (fun i j hij => h.ortho hij)
  · apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
    rw [← h.complete]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun j => Ideal.span {e j}) i) (Ideal.mem_span_singleton_self (e i))
  · exact SerialHelpers.chain_of_cu (h.idem i) (hcu i)

/-- Left seriality passes to the quotient by the singular ideal. -/
theorem left_serial_singularQuotient (h77 : P_77.left R) :
    P_77.left (R ⧸ (singularIdeal R).asIdeal) := by
  classical
  obtain ⟨ι, _, e, h, hcu⟩ := NoethSerial.exists_family_left h77
  let π := Ideal.Quotient.mk (singularIdeal R).asIdeal
  exact serial_of_family (h.map π) (fun i =>
    cu_map_of_surjective π Ideal.Quotient.mk_surjective (hcu i) (h.idem i))

/-- Nonzero Peirce entries in the singular quotient cancel on the left of their source. -/
theorem cancel_in_singularQuotient {e p : R} (he : IsIdempotentElem e)
    (hcu : NoethSerial.CU e) (hp : e * p = p) (hpZ : p ∉ singularIdeal R)
    {x : R ⧸ (singularIdeal R).asIdeal}
    (hx : x * Ideal.Quotient.mk (singularIdeal R).asIdeal e = x)
    (hxp : x * Ideal.Quotient.mk (singularIdeal R).asIdeal p = 0) : x = 0 := by
  let π := Ideal.Quotient.mk (singularIdeal R).asIdeal
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change π a * π e = π a at hx
  change π a * π p = 0 at hxp
  have haz : a * e * p ∈ singularIdeal R := TwoSidedIdeal.mem_asIdeal.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (show π (a * e * p) = 0 by
      simpa only [map_mul, hx] using hxp))
  rw [← hx, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
    (mem_singularIdeal_of_mul_mem_singularIdeal he hcu hp hpZ
      (by rw [mul_assoc, he.eq]) haz))

/-- Modulo-singular column pivots in a left ideal can be made pure by column elimination.
Each resulting pivot dominates the singular elements in its column. -/
theorem singularIdeal_le_of_column_pivots {ι : Type*} [Fintype ι] {e : ι → R}
    (h : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i)) (I : Ideal R)
    (hI : ∀ j, e j ≠ 0 → ∃ x ∈ I, x * e j ∉ singularIdeal R ∧
      ∀ k, k ≠ j → x * e k ∈ singularIdeal R) :
    (singularIdeal R).asIdeal ≤ I := by
  classical
  have pivots (s : Finset ι) : ∀ j, e j ≠ 0 → ∃ x ∈ I, x * e j ∉ singularIdeal R ∧
      (∀ k, k ≠ j → x * e k ∈ singularIdeal R) ∧
      ∀ k ∈ s, k ≠ j → x * e k = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro j hj
      obtain ⟨x, hxI, hxj, hxk⟩ := hI j hj
      exact ⟨x, hxI, hxj, hxk, by simp⟩
    | insert k s _ ih =>
      intro j hj
      obtain ⟨x, hxI, hxj, hxZ, hx0⟩ := ih j hj
      by_cases hkj : k = j
      · exact ⟨x, hxI, hxj, hxZ, fun l hl hlj => by
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact (hlj hkj).elim
          · exact hx0 l hl hlj⟩
      by_cases hk : e k = 0
      · exact ⟨x, hxI, hxj, hxZ, fun l hl hlj => by
          rcases Finset.mem_insert.mp hl with rfl | hl
          · rw [hk, mul_zero]
          · exact hx0 l hl hlj⟩
      obtain ⟨y, hyI, hyk, hyZ, hy0⟩ := ih k hk
      obtain ⟨r, hr⟩ : ∃ r, x * e k = r * (y * e k) := by
        rcases hcu k (x * e k) (y * e k)
            (by rw [mul_assoc, (h.idem k).eq]) (by rw [mul_assoc, (h.idem k).eq]) with hcmp | hcmp
        · exact hcmp
        · obtain ⟨r, hr⟩ := hcmp
          exact False.elim (hyk (hr ▸ ((singularIdeal R).mul_mem_left r _ (hxZ k hkj))))
      refine ⟨x - r * y, I.sub_mem hxI (I.mul_mem_left r hyI), ?_, ?_, ?_⟩
      · rw [sub_mul, mul_assoc]
        intro hZ
        have hc := (singularIdeal R).mul_mem_left r _ (hyZ j (Ne.symm hkj))
        exact hxj (by simpa only [sub_add_cancel] using (singularIdeal R).add_mem hZ hc)
      · intro l hlj
        rw [sub_mul, mul_assoc]
        by_cases hlk : l = k
        · subst l
          rw [hr, sub_self]
          exact (singularIdeal R).zero_mem
        · exact (singularIdeal R).sub_mem (hxZ l hlj)
            ((singularIdeal R).mul_mem_left r _ (hyZ l hlk))
      · intro l hl hlj
        rw [sub_mul, mul_assoc]
        rcases Finset.mem_insert.mp hl with rfl | hl
        · rw [hr, sub_self]
        · have hlk : l ≠ k := by
            intro hlk
            subst l
            exact ‹k ∉ s› hl
          rw [hx0 l hl hlj, hy0 l hl hlk, mul_zero, sub_zero]
  intro z hz
  have hzZ := TwoSidedIdeal.mem_asIdeal.mp hz
  have hzcol (j : ι) : z * e j ∈ I := by
    by_cases hj : e j = 0
    · rw [hj, mul_zero]
      exact I.zero_mem
    obtain ⟨x, hx, hxj, _, hx0⟩ := pivots Finset.univ j hj
    have hxfix : x * e j = x := by
      conv_rhs => rw [← mul_one x, ← h.complete, Finset.mul_sum]
      exact (Finset.sum_eq_single j (fun l _ hl => hx0 l (Finset.mem_univ l) hl)
        (fun hjnot => (hjnot (Finset.mem_univ j)).elim)).symm
    have hzcolZ : z * e j ∈ singularIdeal R := (singularIdeal R).mul_mem_right z _ hzZ
    rcases hcu j (z * e j) x (by rw [mul_assoc, (h.idem j).eq]) hxfix with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr ▸ I.mul_mem_left r hx
    · apply False.elim
      apply hxj
      rw [hxfix, hr]
      exact (singularIdeal R).mul_mem_left r _ hzcolZ
  rw [← mul_one z, ← h.complete, Finset.mul_sum]
  exact Submodule.sum_mem _ fun j _ => hzcol j

/-- In a left serial ring, every regular principal left ideal contains the singular ideal. -/
theorem singularIdeal_le_range_mulRight_of_regular (h77 : P_77.left R) {s : R}
    (hs : s ∈ nonZeroDivisors R) :
    (singularIdeal R).asIdeal ≤ LinearMap.range (LinearMap.mulRight R s) := by
  classical
  obtain ⟨ι, _, e, h, hcu⟩ := NoethSerial.exists_family_left h77
  let I := (singularIdeal R).asIdeal
  let S := R ⧸ I
  let π : R →+* S := Ideal.Quotient.mk I
  have hdim : HasFiniteUniformDimension S S :=
    P_85_left_of_P_77_left (left_serial_singularQuotient h77)
  have hess := Goldie.isEssential_range_mulRight hdim
    (mem_nonZeroDivisors_iff.mp (map_mem_nonZeroDivisors_singularQuotient h77 hs)).2
  refine singularIdeal_le_of_column_pivots h hcu _ fun j hj => ?_
  have he0 : π (e j) ≠ 0 := fun he =>
    hj (eq_zero_of_idem_mem_singularIdeal (h.idem j)
      (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)))
  obtain ⟨u, hu, huR⟩ := exists_smul_mem_of_isEssentialIn
    (isEssentialIn_top_iff.mpr hess) (Submodule.mem_top : π (e j) ∈ (⊤ : Submodule S S)) he0
  obtain ⟨a, ha⟩ := Goldie.mem_range_mulRight.mp huR
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hb : π (b * s) = u * π (e j) := by
    simpa only [map_mul, smul_eq_mul] using ha
  refine ⟨b * s, Goldie.mem_range_mulRight.mpr ⟨b, rfl⟩, ?_, fun k hkj => ?_⟩
  · intro hz
    have hz' : π ((b * s) * e j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hz)
    apply hu
    rw [map_mul, hb, mul_assoc, ← map_mul, (h.idem j).eq] at hz'
    exact hz'
  · apply TwoSidedIdeal.mem_asIdeal.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π ((b * s) * e k) = 0
    rw [map_mul, hb, mul_assoc, ← map_mul, h.ortho hkj.symm, map_zero, mul_zero]

/-- The right action of a regular element on the left singular ideal is surjective. -/
theorem exists_singular_mul_regular (h77 : P_77.left R) {z s : R}
    (hz : z ∈ singularIdeal R) (hs : s ∈ nonZeroDivisors R) :
    ∃ y ∈ singularIdeal R, y * s = z := by
  obtain ⟨y, hy⟩ := Goldie.mem_range_mulRight.mp
    (singularIdeal_le_range_mulRight_of_regular h77 hs (TwoSidedIdeal.mem_asIdeal.mpr hz))
  exact ⟨y, mem_singularIdeal_of_mul_regular_right hs (hy.symm ▸ hz), hy⟩

/-- A left serial ring modulo its left singular ideal is left nonsingular. -/
theorem isLeftNonsingular_singularQuotient (h77 : P_77.left R) :
    IsLeftNonsingular (R ⧸ (singularIdeal R).asIdeal) := by
  classical
  obtain ⟨ι, _, e, h, hcu⟩ := NoethSerial.exists_family_left h77
  let I := (singularIdeal R).asIdeal
  let S := R ⧸ I
  let π : R →+* S := Ideal.Quotient.mk I
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change IsEssential (leftAnnihilator {π a}) at hx
  have hrow (j : ι) : π (e j) * π a = 0 := by
    by_contra hp
    have hpi : π (e j) ≠ 0 := fun hz => hp (by rw [hz, zero_mul])
    have hpZ : e j * a ∉ singularIdeal R := fun hz => hp (by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hz))
    obtain ⟨c, hc, hca⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr hx) (Submodule.mem_top : π (e j) ∈ (⊤ : Submodule S S)) hpi
    rw [mem_leftAnnihilator_singleton] at hca
    apply hc
    change c * π (e j) = 0
    refine cancel_in_singularQuotient (h.idem j) (hcu j)
      (by rw [← mul_assoc, (h.idem j).eq]) hpZ ?_ ?_
    · rw [mul_assoc, ← map_mul, (h.idem j).eq]
    · change c * π (e j) * π (e j * a) = 0
      rw [map_mul, ← mul_assoc, mul_assoc c, ← map_mul, (h.idem j).eq]
      exact hca
  have hsum : ∑ i, π (e i) = 1 := by rw [← map_sum, h.complete, map_one]
  change π a = 0
  rw [← one_mul (π a), ← hsum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => hrow i

/-- A regular element with essential generated left ideal is a unit in the maximal left quotient. -/
theorem isUnit_ofRing_of_regular_of_finiteUniformDim {B : Type*} [Ring B]
    (hns : IsLeftNonsingular B) (hdim : HasFiniteUniformDimension B B) {s : B}
    (hs : s ∈ nonZeroDivisors B) : IsUnit (MaxLeftQuotientRing.ofRing s) := by
  classical
  let f := LinearMap.mulRight B s
  have hf := Goldie.injective_mulRight (mem_nonZeroDivisors_iff.mp hs).2
  let E := LinearEquiv.ofInjective f hf
  obtain ⟨v, hv⟩ := MaxLeftQuotientRing.exists_mul_eq_of_linearMap hns f.range E.symm.toLinearMap
  have hsv : MaxLeftQuotientRing.ofRing s * v = 1 := by
    simpa [f, E] using hv (E 1)
  have hvs : v * MaxLeftQuotientRing.ofRing s = 1 := by
    apply sub_eq_zero.mp
    apply MaxLeftQuotientRing.eq_zero_of_forall_ofRing_mul_eq_zero
      (isDenseLeftIdeal_of_isEssential hns
        (Goldie.isEssential_range_mulRight hdim (mem_nonZeroDivisors_iff.mp hs).2))
    intro x hx
    obtain ⟨r, rfl⟩ := Goldie.mem_range_mulRight.mp hx
    rw [map_mul, mul_sub, mul_one, ← mul_assoc, mul_assoc (MaxLeftQuotientRing.ofRing r),
      hsv, mul_one, sub_self]
  exact ⟨⟨_, v, hsv, hvs⟩, rfl⟩

section RightLocalization

open MulOpposite OreLocalization

variable [OreSet (nonZeroDivisors Rᵐᵒᵖ)]

/-- The classical right fractions, realized using the opposite of the left localization. -/
abbrev RightFractions (R : Type u) [Ring R] [OreSet (nonZeroDivisors Rᵐᵒᵖ)] :=
  (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ

noncomputable def rightNumerator : R →+* RightFractions R :=
  (RingHom.op GoldieQuotient.ι).comp (RingEquiv.opOp R).toRingHom

theorem rightNumerator_apply (r : R) :
    rightNumerator r = op (GoldieQuotient.ι (op r)) := rfl

theorem rightNumerator_injective : Function.Injective (rightNumerator (R := R)) :=
  fun _ _ h => op_injective (GoldieQuotient.ι_injective (op_injective h))

theorem isUnit_rightNumerator {s : R} (hs : s ∈ nonZeroDivisors R) :
    IsUnit (rightNumerator s) :=
  isUnit_op.mpr (GoldieQuotient.isUnit_ι ⟨op s, op_mem_nonZeroDivisors hs⟩)

theorem exists_rightDenominator (x : RightFractions R) :
    ∃ (a : R) (s : nonZeroDivisors R), x * rightNumerator (s : R) = rightNumerator a := by
  obtain ⟨a, s, hs⟩ := GoldieQuotient.exists_mul_eq (unop x)
  refine ⟨unop a, ⟨unop (s : Rᵐᵒᵖ), unop_mem_nonZeroDivisors s.property⟩, ?_⟩
  apply unop_injective
  simpa [rightNumerator_apply] using hs

/-- The right localization maps to the maximal left quotient of the singular quotient. -/
noncomputable def rightFractionsToMax (h77 : P_77.left R) :
    RightFractions R →+* MaxLeftQuotientRing (R ⧸ (singularIdeal R).asIdeal) := by
  let f := MaxLeftQuotientRing.ofRing.comp (Ideal.Quotient.mk (singularIdeal R).asIdeal)
  have hf (s : Rᵐᵒᵖ) (hs : s ∈ nonZeroDivisors Rᵐᵒᵖ) : IsUnit ((RingHom.op f) s) :=
    isUnit_op.mpr (isUnit_ofRing_of_regular_of_finiteUniformDim (isLeftNonsingular_singularQuotient h77)
      (P_85_left_of_P_77_left (left_serial_singularQuotient h77))
      (map_mem_nonZeroDivisors_singularQuotient h77 (unop_mem_nonZeroDivisors hs)))
  exact (RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op (GoldieQuotient.lift (RingHom.op f) hf))

@[simp]
theorem rightFractionsToMax_rightNumerator (h77 : P_77.left R) (r : R) :
    rightFractionsToMax h77 (rightNumerator r) =
      MaxLeftQuotientRing.ofRing (Ideal.Quotient.mk (singularIdeal R).asIdeal r) := by
  let f := MaxLeftQuotientRing.ofRing.comp (Ideal.Quotient.mk (singularIdeal R).asIdeal)
  have hf (s : Rᵐᵒᵖ) (hs : s ∈ nonZeroDivisors Rᵐᵒᵖ) : IsUnit ((RingHom.op f) s) :=
    isUnit_op.mpr (isUnit_ofRing_of_regular_of_finiteUniformDim (isLeftNonsingular_singularQuotient h77)
      (P_85_left_of_P_77_left (left_serial_singularQuotient h77))
      (map_mem_nonZeroDivisors_singularQuotient h77 (unop_mem_nonZeroDivisors hs)))
  change unop (GoldieQuotient.lift (RingHom.op f) hf (GoldieQuotient.ι (op r))) = f r
  rw [GoldieQuotient.lift_ι]
  rfl

/-- The singular ideal is the full kernel in the classical right fractions.
Absorption by regular elements keeps every kernel fraction in the original ring. -/
theorem rightFractionsToMax_eq_zero_iff (h77 : P_77.left R) (x : RightFractions R) :
    rightFractionsToMax h77 x = 0 ↔ ∃ z ∈ singularIdeal R, rightNumerator z = x := by
  constructor
  · intro hx
    obtain ⟨a, s, hs⟩ := exists_rightDenominator x
    have ha0 : rightFractionsToMax h77 (rightNumerator a) = 0 := by
      rw [← hs, map_mul, hx, zero_mul]
    rw [rightFractionsToMax_rightNumerator, ← map_zero MaxLeftQuotientRing.ofRing] at ha0
    have haZ : a ∈ singularIdeal R := TwoSidedIdeal.mem_asIdeal.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (MaxLeftQuotientRing.ofRing_injective ha0))
    obtain ⟨z, hz, hzs⟩ := exists_singular_mul_regular h77 haZ s.property
    refine ⟨z, hz, ?_⟩
    exact (isUnit_rightNumerator s.property).mul_right_cancel (by rw [← map_mul, hzs, hs])
  · rintro ⟨z, hz, rfl⟩
    rw [rightFractionsToMax_rightNumerator,
      Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hz), map_zero]

/-- Two right fractions have a common regular right denominator. -/
theorem exists_common_rightDenominator (x y : RightFractions R) :
    ∃ (a b : R) (s : nonZeroDivisors R), x * rightNumerator (s : R) = rightNumerator a ∧
      y * rightNumerator (s : R) = rightNumerator b := by
  obtain ⟨a, s, hs⟩ := exists_rightDenominator x
  obtain ⟨b, t, ht⟩ := exists_rightDenominator y
  let t' : nonZeroDivisors Rᵐᵒᵖ := ⟨op (t : R), op_mem_nonZeroDivisors t.property⟩
  let u := oreDenom (op (s : R)) t'
  let c := unop (oreNum (op (s : R)) t')
  have hce : (s : R) * unop (u : Rᵐᵒᵖ) = (t : R) * c := by
    simpa [t', c, u] using congrArg unop (ore_eq (op (s : R)) t')
  refine ⟨a * unop (u : Rᵐᵒᵖ), b * c,
    s * ⟨unop (u : Rᵐᵒᵖ), unop_mem_nonZeroDivisors u.property⟩, ?_, ?_⟩
  · change x * rightNumerator ((s : R) * unop (u : Rᵐᵒᵖ)) = _
    rw [map_mul, ← mul_assoc, hs, ← map_mul]
  · change y * rightNumerator ((s : R) * unop (u : Rᵐᵒᵖ)) = _
    rw [hce, map_mul, ← mul_assoc, ht, ← map_mul]

/-- Nonsingular column entries remain injective in the right fractions.
The maximal left quotient handles the nonsingular image. Absorption handles its kernel. -/
theorem rightFractions_column_cancel (h77 : P_77.left R) {e p : R}
    (he : IsIdempotentElem e) (hcu : NoethSerial.CU e) (hp : e * p = p)
    (hpZ : p ∉ singularIdeal R) (x : RightFractions R) (hxe : x * rightNumerator e = x)
    (hxp : x * rightNumerator p = 0) : x = 0 := by
  let ρ := rightFractionsToMax h77
  let S := R ⧸ (singularIdeal R).asIdeal
  let π : R →+* S := Ideal.Quotient.mk (singularIdeal R).asIdeal
  have hρe : ρ x * MaxLeftQuotientRing.ofRing (π e) = ρ x := by
    rw [← rightFractionsToMax_rightNumerator h77, ← map_mul, hxe]
  have hρp : ρ x * MaxLeftQuotientRing.ofRing (π p) = 0 := by
    rw [← rightFractionsToMax_rightNumerator h77, ← map_mul, hxp, map_zero]
  have hρx : ρ x = 0 := by
    by_contra hn
    obtain ⟨d, b, hdb, hb⟩ := MaxLeftQuotientRing.exists_ofRing_mul_eq_ne_zero hn
    have hbe : b * π e = b := MaxLeftQuotientRing.ofRing_injective (by
      rw [map_mul, ← hdb, mul_assoc, hρe])
    have hbp : b * π p = 0 := MaxLeftQuotientRing.ofRing_injective (by
      rw [map_mul, map_zero, ← hdb, mul_assoc, hρp, mul_zero])
    exact hb (cancel_in_singularQuotient he hcu hp hpZ hbe hbp)
  obtain ⟨z, _, rfl⟩ := (rightFractionsToMax_eq_zero_iff h77 x).mp hρx
  rw [← map_zero rightNumerator] at hxp ⊢
  apply congrArg rightNumerator
  apply column_cancel_of_not_mem_singularIdeal he hcu hp hpZ
  · rw [← map_mul] at hxe
    exact rightNumerator_injective hxe
  · rw [← map_mul] at hxp
    exact rightNumerator_injective hxp

/-- The uniserial columns remain uniserial in the classical right fractions. -/
theorem cu_rightFractions_of_family {ι : Type u} [Fintype ι] {e : ι → R}
    (h : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i)) :
    ∀ j, NoethSerial.CU (rightNumerator (e j)) := by
  classical
  have h77 := serial_of_family h hcu
  let ν : R →+* RightFractions R := rightNumerator
  intro j x y hx hy
  change x * ν (e j) = x at hx
  change y * ν (e j) = y at hy
  by_cases hej : e j = 0
  · left
    refine ⟨0, ?_⟩
    rw [hej, map_zero, mul_zero] at hx
    rw [← hx, zero_mul]
  obtain ⟨a, b, s, ha, hb⟩ := exists_common_rightDenominator x y
  change x * ν (s : R) = ν a at ha
  change y * ν (s : R) = ν b at hb
  have hejs : e j * (s : R) ∉ singularIdeal R := fun hs =>
    hej (eq_zero_of_idem_mem_singularIdeal (h.idem j)
      (mem_singularIdeal_of_mul_regular_right s.property hs))
  have hex : ∃ l, (e j * (s : R)) * e l ∉ singularIdeal R := by
    by_contra! hall
    apply hejs
    rw [← mul_one (e j * (s : R)), ← h.complete, Finset.mul_sum]
    exact (singularIdeal R).asIdeal.sum_mem (fun l _ => hall l)
  obtain ⟨l, hl⟩ := hex
  let p := e j * (s : R) * e l
  have hejp : e j * p = p := by simp only [p, ← mul_assoc, (h.idem j).eq]
  have hxpl : x * ν p = ν (a * e l) := by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, hx, ha, ← map_mul]
  have hypl : y * ν p = ν (b * e l) := by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, hy, hb, ← map_mul]
  have hcancel {v w : RightFractions R} (hv : v * ν (e j) = v)
      (hw : w * ν (e j) = w) (hvw : v * ν p = w * ν p) : v = w := by
    apply sub_eq_zero.mp
    refine rightFractions_column_cancel h77 (h.idem j) (hcu j) hejp hl (v-w) ?_ ?_
    · rw [sub_mul, hv, hw]
    · rw [sub_mul, hvw, sub_self]
  rcases hcu l (a * e l) (b * e l)
      (by rw [mul_assoc, (h.idem l).eq]) (by rw [mul_assoc, (h.idem l).eq]) with
      ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨ν r, hcancel hx (by rw [mul_assoc, hy])
      (by rw [hxpl, hr, map_mul, mul_assoc, hypl])⟩
  · exact Or.inr ⟨ν r, hcancel hy (by rw [mul_assoc, hx])
      (by rw [hypl, hr, map_mul, mul_assoc, hxpl])⟩

/-- The classical right quotient of a left serial ring is left serial. -/
theorem left_serial_rightFractions (h77 : P_77.left R) :
    P_77.left (RightFractions R) := by
  classical
  obtain ⟨ι, _, e, h, hcu⟩ := NoethSerial.exists_family_left h77
  exact serial_of_family (h.map (rightNumerator (R := R))) (cu_rightFractions_of_family h hcu)

/-- An entry of a right fraction either belongs to the original ring or has a
left partial inverse there. Compare after clearing a common right denominator. -/
theorem rightFraction_entry_or_leftInverse {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i))
    {x : RightFractions R} {j : ι} (hx : x * rightNumerator (e j) = x) :
    (∃ a : R, rightNumerator a = x) ∨ ∃ a : R, rightNumerator a * x = rightNumerator (e j) := by
  classical
  let ν : R →+* RightFractions R := rightNumerator
  have h77 := serial_of_family he hcu
  by_cases hj : e j = 0
  · left
    refine ⟨0, ?_⟩
    simpa only [hj, map_zero, mul_zero] using hx
  obtain ⟨a, s, hs⟩ := exists_rightDenominator x
  have hn : e j * (s : R) ∉ singularIdeal R := fun hz =>
    hj (eq_zero_of_idem_mem_singularIdeal (he.idem j)
      (mem_singularIdeal_of_mul_regular_right s.property hz))
  have hp : ∃ k, e j * (s : R) * e k ∉ singularIdeal R := by
    by_contra! h
    apply hn
    rw [← mul_one (e j * (s : R)), ← he.complete, Finset.mul_sum]
    exact (singularIdeal R).asIdeal.sum_mem (fun k _ => h k)
  obtain ⟨k, hk⟩ := hp
  let p := e j * (s : R) * e k
  have hjp : e j * p = p := by simp only [p, ← mul_assoc, (he.idem j).eq]
  have hxp : x * ν p = ν (a * e k) := by
    simp only [p, map_mul, ← mul_assoc]
    change x * ν (e j) = x at hx
    change x * ν (s : R) = ν a at hs
    rw [hx, hs]
  have hpR : p * e k = p := by simp only [p, mul_assoc, (he.idem k).eq]
  have hcancel {v w : RightFractions R} (hv : v * ν (e j) = v) (hw : w * ν (e j) = w)
      (heq : v * ν p = w * ν p) : v = w := by
    apply sub_eq_zero.mp
    refine rightFractions_column_cancel h77 (he.idem j) (hcu j) hjp hk (v - w) ?_ ?_
    · rw [sub_mul, hv, hw]
    · rw [sub_mul, heq, sub_self]
  rcases hcu k (a * e k) p (by rw [mul_assoc, (he.idem k).eq]) hpR with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    refine ⟨c * e j, hcancel ?_ hx ?_⟩
    · rw [← map_mul, mul_assoc, (he.idem j).eq]
    · rw [hxp, ← map_mul, mul_assoc, hjp, ← hc]
  · right
    refine ⟨c, hcancel (by rw [mul_assoc, hx]) (by rw [← map_mul, (he.idem j).eq]) ?_⟩
    rw [mul_assoc, hxp, ← map_mul, ← hc, ← map_mul, hjp]

/-- The embedded singular ideal lies in the Jacobson radical of the right quotient. -/
theorem mem_jacobson_of_rightFractionsToMax_eq_zero (h77 : P_77.left R) {x : RightFractions R}
    (hx : rightFractionsToMax h77 x = 0) : x ∈ Ring.jacobson (RightFractions R) := by
  classical
  obtain ⟨ι, _, e, h, hcu⟩ := NoethSerial.exists_family_left h77
  let ν : R →+* RightFractions R := rightNumerator
  let ρ := rightFractionsToMax h77
  have hQ := h.map ν
  have hcol (i : ι) : x * ν (e i) ∈ Ring.jacobson (RightFractions R) := by
    by_cases hi : e i = 0
    · simp [hi]
    refine SerialHelpers.mem_jacobson_of_cu (hQ.idem i)
      (cu_rightFractions_of_family h hcu i) (by rw [mul_assoc]; exact congrArg (x * ·) (hQ.idem i).eq) ?_
    intro r hr
    change r * (x * ν (e i)) = ν (e i) at hr
    have hn : ρ (ν (e i)) = 0 := by
      rw [← hr, map_mul, map_mul, show ρ x = 0 from hx, zero_mul, mul_zero]
    have heZ : e i ∈ singularIdeal R := by
      rw [show ρ (ν (e i)) = MaxLeftQuotientRing.ofRing
        (Ideal.Quotient.mk (singularIdeal R).asIdeal (e i)) from
          rightFractionsToMax_rightNumerator h77 (e i), ← map_zero MaxLeftQuotientRing.ofRing] at hn
      exact TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (MaxLeftQuotientRing.ofRing_injective hn))
    exact hi (eq_zero_of_idem_mem_singularIdeal (h.idem i) heZ)
  have hsum : ∑ i, ν (e i) = 1 := hQ.complete
  rw [← mul_one x, ← hsum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun i _ => hcol i

/-- A maximal pivot in an invertible column has a left partial inverse in the
right fractions. This uses left comparability in the original ring. -/
theorem exists_partialLeftInverse_of_columnPivot {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) {s : R} (hs : s ∈ nonZeroDivisors R)
    (i j : ι) (hp : ∀ k, ∃ a : R, e k * s * e j = a * (e i * s * e j)) :
    ∃ v : RightFractions R, v * rightNumerator (e i * s * e j) =
      rightNumerator (e j) := by
  classical
  let ν : R →+* RightFractions R := rightNumerator
  obtain ⟨u, hu⟩ := isUnit_rightNumerator hs
  choose a ha using hp
  refine ⟨ν (e j) * (↑u⁻¹ : RightFractions R) * ∑ k, ν (a k), ?_⟩
  have hsum : (∑ k, ν (a k)) * ν (e i * s * e j) = ν s * ν (e j) := by
    rw [Finset.sum_mul]
    simp only [← map_mul, ← ha, ← map_sum, ← Finset.sum_mul, he.complete, one_mul]
  change ν (e j) * (↑u⁻¹ : RightFractions R) * (∑ k, ν (a k)) *
    ν (e i * s * e j) = ν (e j)
  rw [mul_assoc _ (∑ k, ν (a k)), hsum, ← mul_assoc _ (ν s), mul_assoc (ν (e j)),
    ← hu, Units.inv_mul, mul_one, ← map_mul, (he.idem j).eq]

/-- A split surjection onto a nonzero column of the right fractions is an isomorphism. -/
theorem exists_partialInverse {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ k, NoethSerial.CU (e k))
    {P : RightFractions R} {i j : ι} (hj : e j ≠ 0)
    (hip : rightNumerator (e i) * P = P) (hpj : P * rightNumerator (e j) = P)
    {v : RightFractions R} (hv : v * P = rightNumerator (e j)) :
    ∃ q : RightFractions R,
      rightNumerator (e j) * q = q ∧ q * rightNumerator (e i) = q ∧
      q * P = rightNumerator (e j) ∧
      P * q = rightNumerator (e i) := by
  let ν : R →+* RightFractions R := rightNumerator
  let q := ν (e j) * v * ν (e i)
  have hqp : q * P = ν (e j) := by
    dsimp only [q]
    rw [mul_assoc, hip, mul_assoc, hv, ← map_mul, (he.idem j).eq]
  have hqi : q * ν (e i) = q := by
    dsimp only [q]
    rw [mul_assoc, ← map_mul, (he.idem i).eq]
  have hjq : ν (e j) * q = q := by
    dsimp only [q]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, (he.idem j).eq]
  have hne : P * q ≠ 0 := by
    intro h
    apply hj
    apply rightNumerator_injective
    change ν (e j) = ν 0
    rw [map_zero]
    calc
      ν (e j) = q * P := hqp.symm
      _ = q * ((P * q) * P) := by rw [mul_assoc P q P, hqp, hpj]; exact hqp.symm
      _ = 0 := by rw [h, zero_mul, mul_zero]
  have hid : P * q * (P * q) = P * q := by
    rw [mul_assoc, ← mul_assoc q P q, hqp, hjq]
  have hi : ν (e i) * ν (e i) = ν (e i) := by rw [← map_mul, (he.idem i).eq]
  have hl : ν (e i) * (P * q) = P * q := by rw [← mul_assoc, hip]
  have hr : (P * q) * ν (e i) = P * q := by rw [mul_assoc, hqi]
  have ho₁ : (ν (e i) - P*q) * (P*q) = 0 := by rw [sub_mul, hl, hid, sub_self]
  have ho₂ : (P*q) * (ν (e i) - P*q) = 0 := by rw [mul_sub, hr, hid, sub_self]
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := cu_rightFractions_of_family he hcu i (P*q) (ν (e i)-P*q)
    hr (by rw [sub_mul, hi, hr])
  · exfalso
    exact hne (calc
      P * q = (P * q) * (P * q) := hid.symm
      _ = (k * (ν (e i) - P*q)) * (P*q) := congrArg (· * (P*q)) hk
      _ = 0 := by rw [mul_assoc, ho₁, mul_zero])
  · have hz : ν (e i) - P * q = 0 := by
      calc
        ν (e i) - P * q = (ν (e i)-P*q) * (ν (e i)-P*q) := by
          rw [mul_sub, sub_mul, hi, hr, ho₁, sub_zero]
        _ = (k * (P*q)) * (ν (e i)-P*q) := congrArg (· * (ν (e i)-P*q)) hk
        _ = 0 := by rw [mul_assoc, ho₂, mul_zero]
    exact ⟨q, hjq, hqi, hqp, (sub_eq_zero.mp hz).symm⟩

/-- In the localization, a nonzero target column and a left partial inverse
make a maximal pivot an isomorphism of columns. -/
theorem exists_partialInverse_of_columnPivot {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ k, NoethSerial.CU (e k))
    {s : R} (hs : s ∈ nonZeroDivisors R) (i j : ι) (hj : e j ≠ 0)
    (hp : ∀ k, ∃ a : R, e k * s * e j = a * (e i * s * e j)) :
    ∃ q : RightFractions R,
      q * rightNumerator (e i * s * e j) = rightNumerator (e j) ∧
      rightNumerator (e i * s * e j) * q = rightNumerator (e i) := by
  obtain ⟨v, hv⟩ := exists_partialLeftInverse_of_columnPivot he hs i j hp
  obtain ⟨q, _, _, hqp, hpq⟩ := exists_partialInverse he hcu (i := i) hj
    (by rw [← map_mul]; simp only [← mul_assoc, (he.idem i).eq])
    (by rw [← map_mul]; simp only [mul_assoc, (he.idem j).eq]) hv
  exact ⟨q, hqp, hpq⟩

/-- A nonradical entry between uniserial columns becomes an isomorphism in the right fractions. -/
private theorem partialInverse_of_not_mem_jacobson {ι : Type u} [Fintype ι]
    {e : ι → R} (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i))
    {p : R} {i j : ι} (hpL : e i * p = p) (hpR : p * e j = p)
    (hp : rightNumerator p ∉ Ring.jacobson (RightFractions R)) :
    ∃ q : RightFractions R, rightNumerator (e j) * q = q ∧ q * rightNumerator (e i) = q ∧
      q * rightNumerator p = rightNumerator (e j) ∧
      rightNumerator p * q = rightNumerator (e i) := by
  let Q := RightFractions R
  let ν : R →+* Q := rightNumerator
  let E := ν (e j)
  let P := ν p
  let J := Ring.jacobson Q
  let π := Ideal.Quotient.mk J
  have hE : IsIdempotentElem E := (he.idem j).map ν
  have hPE : P * E = P := by rw [← map_mul, hpR]
  have hj : e j ≠ 0 := by
    intro hz
    have hp0 : p = 0 := by rw [← hpR, hz, mul_zero]
    exact hp (by simp [hp0])
  have hE0 : E ≠ 0 := fun h => hj (rightNumerator_injective (by simpa only [map_zero] using h))
  have hl := isLocalIdempotent_of_chain hE hE0
    (SerialHelpers.chain_of_cu hE (cu_rightFractions_of_family he hcu j))
  have hP0 : π P ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hle : (Ideal.span {π P} : Ideal _) ≤ Ideal.span {π E} := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change π P ∈ (Ideal.span {π E} : Ideal _)
    apply (TauCeti.mem_span_singleton_iff_mul_eq_self (hE.map π)).mpr
    rw [← map_mul, hPE]
  have hne : (Ideal.span {π P} : Ideal _) ≠ ⊥ := by
    intro h
    exact hP0 (by simpa [h] using Ideal.mem_span_singleton_self (π P))
  have heq := (hl.isAtom_span_quotient.le_iff.mp hle).resolve_left hne
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
    (show π E ∈ (Ideal.span {π P} : Ideal _) by rw [heq]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [smul_eq_mul, ← map_mul] at hv
  let b := E * (c * P)
  have hbL : E * b = b := by simp only [b, ← mul_assoc, hE.eq]
  have hbR : b * E = b := by simp only [b, mul_assoc, hPE]
  have hb : π b = π E := by rw [map_mul π E, hv, ← map_mul, hE.eq]
  have hbJ : b ∉ J := fun h => hl.not_mem_jacobson
    (Ideal.Quotient.eq_zero_iff_mem.mp (hb.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)))
  obtain ⟨d, _, _, _, hdb⟩ := (hl.mem_jacobson_or_isUnit b hbL hbR).resolve_left hbJ
  exact exists_partialInverse he hcu hj (by rw [← map_mul, hpL]) (by rw [← map_mul, hpR])
    (v := d * E * c) (by simpa only [mul_assoc] using hdb)

/-- A unit in a directly finite ring and its inverse have the same vanishing upper-right block. -/
private theorem inverse_respects_corner {A : Type*} [Ring A] [IsDedekindFiniteMonoid A]
    {f : A} (hf : IsIdempotentElem f) (u : Aˣ) (hz : f * ↑u * (1 - f) = 0) :
    f * (↑u⁻¹ : A) * (1 - f) = 0 := by
  let g := 1 - f
  have hfg : f * g = 0 := by simp [g, mul_sub, hf.eq]
  have hgf : g * f = 0 := by simp [g, sub_mul, hf.eq]
  have hgg : g * g = g := by simp [g, mul_sub, sub_mul, hf.eq]
  have hsum : f + g = 1 := by simp [g]
  have hfu : f * (u : A) * f = f * (u : A) := by
    have h := congrArg (fun t => f * (u : A) * t) hsum
    rwa [mul_add, show f * (u : A) * g = 0 from hz, add_zero, mul_one] at h
  let a := f * (u : A) * f
  let b := f * (↑u⁻¹ : A) * f
  have hab : a * b = f := by
    simp only [a, b, ← mul_assoc, hfu]
    rw [mul_assoc f, Units.mul_inv, mul_one, hf.eq]
  have hag : a * g = 0 := by simp only [a, mul_assoc _ f, hfg, mul_zero]
  have hga : g * a = 0 := by simp only [a, ← mul_assoc, hgf, zero_mul]
  have hbg : b * g = 0 := by simp only [b, mul_assoc _ f, hfg, mul_zero]
  have hgb : g * b = 0 := by simp only [b, ← mul_assoc, hgf, zero_mul]
  have H : (a + g) * (b + g) = 1 := by
    simp only [add_mul, mul_add, hab, hag, hgb, hgg, zero_add, add_zero, hsum]
  have hba : b * a = f := by
    have H' := mul_eq_one_comm.mp H
    rw [add_mul, mul_add, mul_add, hbg, hga, hgg, add_zero, zero_add, ← hsum] at H'
    exact add_right_cancel H'
  have hv : a * (f * (↑u⁻¹ : A) * g) = 0 := by
    simp only [a, ← mul_assoc, hfu]
    rw [mul_assoc f, Units.mul_inv, mul_one, hfg]
  have hfix : f * (f * (↑u⁻¹ : A) * g) = f * (↑u⁻¹ : A) * g := by
    simp only [← mul_assoc, hf.eq]
  calc
    f * (↑u⁻¹ : A) * g = (b * a) * (f * (↑u⁻¹ : A) * g) := by rw [hba, hfix]
    _ = 0 := by rw [mul_assoc, hv, mul_zero]

/-- The original ring contains a partial unit between any two equivalent nonzero columns
of the right fractions. Reachability by nonradical entries is closed under right fractions
because the corresponding zero block in the semisimple quotient is preserved by inversion. -/
theorem exists_partialUnit_in_ring {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i))
    {i j : ι} (hi : e i ≠ 0) {x y : RightFractions R}
    (hxL : rightNumerator (e i) * x = x) (hxR : x * rightNumerator (e j) = x)
    (hxy : x * y = rightNumerator (e i)) :
    ∃ p : R, e i * p = p ∧ p * e j = p ∧
      ∃ q : RightFractions R,
        q * rightNumerator p = rightNumerator (e j) ∧
        rightNumerator p * q = rightNumerator (e i) := by
  classical
  let Q := RightFractions R
  let ν : R →+* Q := rightNumerator
  let J := Ring.jacobson Q
  let π := Ideal.Quotient.mk J
  let ψ := π.comp ν
  let E := fun k => ψ (e k)
  have hEidem (k : ι) : E k * E k = E k := ((he.idem k).map ψ).eq
  have hEorth {k l : ι} (hkl : k ≠ l) : E k * E l = 0 := by
    rw [← map_mul, he.ortho hkl, map_zero]
  have hEsum : ∑ k, E k = 1 := by simp only [E, ← map_sum, he.complete, map_one]
  let reachable (k : ι) : Prop :=
    ∃ p : R, e i * p = p ∧ p * e k = p ∧ ν p ∉ J
  have hEiJ : ν (e i) ∉ J := fun h =>
    hi (rightNumerator_injective (by
      rw [map_zero]
      exact eq_zero_of_isIdempotentElem_of_mem_jacobson ((he.idem i).map ν) h))
  have hii : reachable i := ⟨e i, (he.idem i).eq, (he.idem i).eq, hEiJ⟩
  by_cases hij : reachable j
  · obtain ⟨p, hpL, hpR, hp⟩ := hij
    obtain ⟨q, _, _, hqp, hpq⟩ := partialInverse_of_not_mem_jacobson he hcu hpL hpR hp
    exact ⟨p, hpL, hpR, q, hqp, hpq⟩
  have hzero (k l : ι) (hk : reachable k) (hl : ¬ reachable l) (r : R) :
      E k * ψ r * E l = 0 := by
    rw [← map_mul, ← map_mul]
    change π (ν (e k * r * e l)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra hr
    obtain ⟨p, hpL, hpR, hp⟩ := hk
    let t := e k * r * e l
    have htL : e k * t = t := by simp only [t, ← mul_assoc, (he.idem k).eq]
    have htR : t * e l = t := by simp only [t, mul_assoc, (he.idem l).eq]
    obtain ⟨q, _, _, _, htq⟩ := partialInverse_of_not_mem_jacobson he hcu htL htR hr
    apply hl
    refine ⟨p * t, by rw [← mul_assoc, hpL], by rw [mul_assoc, htR], fun hpt => hp ?_⟩
    have hpt' : ν (p * t) * q ∈ J := Ideal.mul_mem_right q J hpt
    rw [map_mul, mul_assoc, htq, ← map_mul, hpR] at hpt'
    exact hpt'
  let S := Finset.univ.filter reachable
  let T := Finset.univ.filter (fun k => ¬ reachable k)
  let f := ∑ k ∈ S, E k
  let g := ∑ k ∈ T, E k
  have hS (k : ι) : k ∈ S ↔ reachable k := by simp [S]
  have hT (k : ι) : k ∈ T ↔ ¬ reachable k := by simp [T]
  have hf : IsIdempotentElem f := by
    change f * f = f
    dsimp only [f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem k hk (fun l _ hl => hEorth hl.symm), hEidem]
  have hfg : f + g = 1 := by
    dsimp only [f, g, S, T]
    rw [Finset.sum_filter_add_sum_filter_not, hEsum]
  have hg : g = 1 - f := eq_sub_of_add_eq (by rw [add_comm, hfg])
  have hif : E i * f = E i := by
    dsimp only [f]
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i ((hS i).mpr hii)
      (fun k _ hk => hEorth hk.symm), hEidem]
  have hgj : g * E j = E j := by
    dsimp only [g]
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j ((hT j).mpr hij)
      (fun k _ hk => hEorth hk), hEidem]
  have hblock (r : R) : f * ψ r * g = 0 := by
    dsimp only [f, g]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun l hl => hzero k l ((hS k).mp hk) ((hT l).mp hl) r
  obtain ⟨a, s, hs⟩ := exists_rightDenominator x
  obtain ⟨u, hu⟩ := isUnit_rightNumerator s.property
  let : IsArtinianRing (Q ⧸ J) :=
    (T_75_of_left (left_serial_rightFractions (serial_of_family he hcu))).1
  have hus : ((Units.map π.toMonoidHom u : (Q ⧸ J)ˣ) : Q ⧸ J) = ψ (s : R) :=
    congrArg π hu
  have hblockInv : f * π (↑u⁻¹ : Q) * g = 0 := by
    rw [hg]
    exact inverse_respects_corner hf (Units.map π.toMonoidHom u) (by rw [hus, ← hg]; exact hblock s)
  have hxs : x = ν a * (↑u⁻¹ : Q) := by
    rw [← hs, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hfxg : f * π x * g = 0 := by
    rw [hxs, map_mul, ← mul_assoc]
    have hfa : f * ψ a * f = f * ψ a := by
      have hh := congrArg (fun z => f * ψ a * z) hfg
      simpa only [mul_add, hblock a, add_zero, mul_one] using hh
    change f * ψ a * π (↑u⁻¹ : Q) * g = 0
    calc
      _ = (f * ψ a * f) * π (↑u⁻¹ : Q) * g := by rw [hfa]
      _ = 0 := by rw [mul_assoc (f * ψ a), mul_assoc (f * ψ a), hblockInv, mul_zero]
  have hx0 : π x = 0 := by
    have hxL' : E i * π x = π x := by
      change π (ν (e i)) * π x = π x
      rw [← map_mul]; exact congrArg π hxL
    have hxR' : π x * E j = π x := by
      change π x * π (ν (e j)) = π x
      rw [← map_mul]; exact congrArg π hxR
    calc
      π x = E i * (f * π x * g) * E j := by
        simp only [← mul_assoc, hif, hxL', mul_assoc (π x), hgj, hxR']
      _ = 0 := by rw [hfxg, mul_zero, zero_mul]
  exact False.elim (hEiJ (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hxy, map_mul, hx0, zero_mul])))

/-- Every element of the classical right fractions has a regular left denominator. -/
theorem exists_leftDenominator {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, NoethSerial.CU (e i))
    (a : RightFractions R) :
    ∃ (b : R) (s : nonZeroDivisors R), rightNumerator (s : R) * a = rightNumerator b := by
  classical
  let Q := RightFractions R
  let ν : R →+* Q := rightNumerator
  let E := fun i => ν (e i)
  let entry (i j : ι) := E i * a * E j
  have hE (i : ι) : E i * E i = E i := ((he.idem i).map ν).eq
  have hentryL (i j : ι) : E i * entry i j = entry i j := by
    simp only [entry, ← mul_assoc, hE]
  have hentryR (i j : ι) : entry i j * E j = entry i j := by
    simp only [entry, mul_assoc, hE]
  have step (i j : ι) :
      ∃ m : R, e i * m = m ∧ m * e i = m ∧
        (∃ q : Q, E i * q = q ∧ q * E i = q ∧ q * ν m = E i ∧ ν m * q = E i) ∧
        ∃ c : R, ν m * entry i j = ν c := by
    let x := entry i j
    have hxL : E i * x = x := hentryL i j
    have hxR : x * E j = x := hentryR i j
    have in_ring (c : R) (hc : ν c = x) :
        ∃ m : R, e i * m = m ∧ m * e i = m ∧
          (∃ q : Q, E i * q = q ∧ q * E i = q ∧ q * ν m = E i ∧ ν m * q = E i) ∧
          ∃ c : R, ν m * x = ν c :=
      ⟨e i, (he.idem i).eq, (he.idem i).eq, ⟨E i, hE i, hE i, hE i, hE i⟩, c, hxL.trans hc.symm⟩
    by_cases hij : e i = 0 ∨ e j = 0
    · apply in_ring 0
      rcases hij with hi | hj
      · simp [x, entry, E, hi]
      · simp [x, entry, E, hj]
    obtain ⟨hi, hj⟩ := not_or.mp hij
    rcases rightFraction_entry_or_leftInverse he hcu hxR with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact in_ring c hc
    let h := e j * c * e i
    have hhR : h * e i = h := by simp only [h, mul_assoc, (he.idem i).eq]
    have hhx : ν h * x = E j := by
      simp only [h, map_mul]
      change E j * ν c * E i * x = E j
      rw [mul_assoc (E j * ν c), hxL, mul_assoc, hc, hE]
    obtain ⟨q, _, _, _, hxq⟩ := exists_partialInverse he hcu hj hxL hxR hhx
    have hxh : x * ν h = E i := by
      calc
        x * ν h = (x * ν h) * (x * q) := by
          have hh : ν h * rightNumerator (e i) = ν h := by rw [← map_mul, hhR]
          rw [hxq, mul_assoc x, hh]
        _ = E i := by
          rw [mul_assoc x, ← mul_assoc (ν h), hhx, ← mul_assoc x, hxR, hxq]
    obtain ⟨g, hgL, hgR, v, hvg, _⟩ := exists_partialUnit_in_ring he hcu hi hxL hxR hxh
    have hmL : e i * (g * h) = g * h := by rw [← mul_assoc, hgL]
    have hmR : g * h * e i = g * h := by rw [mul_assoc, hhR]
    have hghx : ν (g * h) * x = ν g := by rw [map_mul, mul_assoc, hhx, ← map_mul, hgR]
    have hleft : (x * v) * ν (g * h) = E i := by
      rw [map_mul, ← mul_assoc, mul_assoc x v, hvg, hxR, hxh]
    exact ⟨g * h, hmL, hmR, exists_partialInverse he hcu hi
      (by rw [← map_mul, hmL]) (by rw [← map_mul, hmR]) hleft, g, hghx⟩
  choose m hmL hmR hmq c hc using step
  have hmin (i : ι) : ∃ j, ∀ k, ∃ r : R, m i j = r * m i k := by
    let : Nonempty ι := ⟨i⟩
    obtain ⟨j, hj⟩ := SerialOre.exists_min_of_comparable (fun k => op (m i k)) (fun k l => by
      rcases hcu i _ _ (hmR i k) (hmR i l) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨op r, congrArg op hr⟩
      · exact Or.inr ⟨op r, congrArg op hr⟩)
    exact ⟨j, fun k => ⟨(hj k).choose.unop, congrArg unop (hj k).choose_spec⟩⟩
  choose j r hr using hmin
  let b (i : ι) := m i (j i)
  choose q hqL hqR hqb hbq using fun i => hmq i (j i)
  have hsum (f g : ι → RightFractions R) (hf : ∀ i, f i * ν (e i) = f i)
      (hg : ∀ i, ν (e i) * g i = g i) :
      (∑ i, f i) * (∑ i, g i) = ∑ i, f i * g i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · intro k _ hk
      rw [← hf i, ← hg k, mul_assoc (f i), ← mul_assoc (ν (e i)), ← map_mul,
        he.ortho hk.symm, map_zero, zero_mul, mul_zero]
    · simp
  have hunit : IsUnit (ν (∑ i, b i)) := by
    refine ⟨⟨ν (∑ i, b i), ∑ i, q i, ?_, ?_⟩, rfl⟩
    · rw [map_sum, hsum _ _ (fun i => by rw [← map_mul]; exact congrArg ν (hmR i (j i))) hqL]
      simp only [b, hbq, E, ← map_sum, he.complete, map_one]
    · rw [map_sum, hsum _ _ hqR (fun i => by rw [← map_mul]; exact congrArg ν (hmL i (j i)))]
      simp only [b, hqb, E, ← map_sum, he.complete, map_one]
  have hreg : ∑ i, b i ∈ nonZeroDivisors R := by
    have h := mem_nonZeroDivisors_iff.mp hunit.mem_nonZeroDivisors
    exact mem_nonZeroDivisors_iff.mpr
      ⟨fun x hx => rightNumerator_injective (by rw [map_zero]; exact h.1 _ (by rw [← map_mul, hx, map_zero])),
       fun x hx => rightNumerator_injective (by rw [map_zero]; exact h.2 _ (by rw [← map_mul, hx, map_zero]))⟩
  have hEsum : ∑ i, E i = 1 := by simp only [E, ← map_sum, he.complete, map_one]
  refine ⟨∑ i, ∑ k, r i k * c i k, ⟨∑ i, b i, hreg⟩, ?_⟩
  change ν (∑ i, b i) * a = _
  calc
    _ = ∑ i, ∑ k, ν (b i) * entry i k := by
      simp only [entry, ← Finset.mul_sum, hEsum, mul_one, ← mul_assoc, E, ← map_mul, b,
        hmR, ← Finset.sum_mul, map_sum]
    _ = _ := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [b]
      rw [hr i k, map_mul ν (r i k), mul_assoc, hc, ← map_mul]

/-- Left Ore descends from the right quotient when each fraction admits
a regular left denominator from the original ring. -/
theorem leftOre_of_leftDenominators
    (h : ∀ x : RightFractions R, ∃ (a : R) (s : nonZeroDivisors R),
      rightNumerator (s : R) * x = rightNumerator a) : P_94.left R := by
  refine SerialOre.P_94_left_of_forall_exists fun a s hs => ?_
  obtain ⟨u, hu⟩ := isUnit_rightNumerator hs
  obtain ⟨b, t, hb⟩ := h (rightNumerator a * (↑u⁻¹ : RightFractions R))
  refine ⟨t, t.property, b, rightNumerator_injective ?_⟩
  have hbs := congrArg (· * rightNumerator s) hb
  rw [mul_assoc, mul_assoc, ← hu, Units.inv_mul, mul_one, hu] at hbs
  simpa only [map_mul] using hbs

end RightLocalization

end SerialOreReversal

/-- A left serial right Ore ring is left Ore. -/
@[dart_ring_theorem]
theorem T_101428 {R : Type*} [Ring R] : P_77.left R ∧ P_94.right R → P_94.left R := by
  rintro ⟨h77, ⟨hOre⟩⟩
  let _ : OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ) := hOre
  obtain ⟨ι, _, e, he, hcu⟩ := NoethSerial.exists_family_left h77
  exact SerialOreReversal.leftOre_of_leftDenominators (SerialOreReversal.exists_leftDenominator he hcu)

end DartLean
