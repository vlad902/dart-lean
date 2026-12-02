module

public import DartLean.Slop.Distributive.DistribSIPierceExtension
public import DartLean.Slop.Distributive.DistribSICentralNil

@[expose] public section

namespace DartLean.PIDistribSI

/-! # Closed ideal cuts and their Pierce stalks -/

open FibredChain DistribSI DistribSITwoPrimal AbelianSAMax DistribPiReg

variable {R : Type*} [Ring R]

/-- Membership in the ideal is preserved by gluing along central idempotents. -/
def IsCentralClosed (I : TwoSidedIdeal R) : Prop :=
  ∀ (S : Set R) (e x : R), (∀ d ∈ S, IsCI d) → IsCI e → (∀ d ∈ S, d * e = d) →
    (∀ y : R, (∀ d ∈ S, y * d = 0) → y * e = 0) →
    (∀ d ∈ S, x * d ∈ I) → x * e ∈ I

theorem centralNil_isCentralClosed (h : Hyp0 R) : IsCentralClosed (centralNil h) :=
  fun _ _ _ => centralNil_closed

/-- Left annihilator of a two-sided ideal, again as a two-sided ideal. -/
def annL (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ n ∈ I, x * n = 0} (fun _ _ => zero_mul _)
    (fun {x y} hx hy n hn => by rw [add_mul, hx n hn, hy n hn, zero_add])
    (fun {x} hx n hn => by rw [neg_mul, hx n hn, neg_zero])
    (fun {x y} hy n hn => by rw [mul_assoc, hy n hn, mul_zero])
    (fun {x y} hx n hn => by rw [mul_assoc, hx _ (I.mul_mem_left _ _ hn)])

theorem mem_annL {I : TwoSidedIdeal R} {x : R} : x ∈ annL I ↔ ∀ n ∈ I, x * n = 0 := by
  apply TwoSidedIdeal.mem_mk'

/-- Right annihilator of a two-sided ideal, again as a two-sided ideal. -/
def annR (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ n ∈ I, n * x = 0} (fun _ _ => mul_zero _)
    (fun {x y} hx hy n hn => by rw [mul_add, hx n hn, hy n hn, zero_add])
    (fun {x} hx n hn => by rw [mul_neg, hx n hn, neg_zero])
    (fun {x y} hy n hn => by rw [← mul_assoc, hy _ (I.mul_mem_right _ _ hn)])
    (fun {x y} hx n hn => by rw [← mul_assoc, hx n hn, zero_mul])

theorem mem_annR {I : TwoSidedIdeal R} {x : R} : x ∈ annR I ↔ ∀ n ∈ I, n * x = 0 := by
  apply TwoSidedIdeal.mem_mk'

theorem annL_isCentralClosed (I : TwoSidedIdeal R) : IsCentralClosed (annL I) := by
  intro S e x hS he _ he0 hx
  refine mem_annL.mpr (fun n hn => ?_)
  rw [he.mid]
  exact he0 _ fun d hd => by rw [← (hS d hd).mid, (mem_annL.mp (hx d hd)) n hn]

theorem annR_isCentralClosed (I : TwoSidedIdeal R) : IsCentralClosed (annR I) := by
  intro S e x _ _ _ he0 hx
  refine mem_annR.mpr (fun n hn => ?_)
  rw [← mul_assoc]
  exact he0 _ fun d hd => by rw [mul_assoc, (mem_annR.mp (hx d hd)) n hn]

theorem exists_largest_centralClosed (h : Hyp0 R) (I : TwoSidedIdeal R) (hI : IsCentralClosed I) (x : R) :
    ∃ e, IsCI e ∧ x * e ∈ I ∧ ∀ f, IsCI f → x * f ∈ I → f * e = f :=
  exists_largest h (fun e => x * e ∈ I)
    (fun e f _ hx _ => by rw [← mul_assoc]; exact I.mul_mem_right _ _ hx)
    (fun S e hS _ he hde hy => hI S e x (fun d hd => (hS d hd).1) he hde hy
      (fun d hd => (hS d hd).2))

theorem exists_maximal_product_support (h : Hyp0 R) (I : TwoSidedIdeal R) (hI : IsCentralClosed I)
    (F : R → R) (hF : ∀ a d, IsCI d → F (a * d) = F a * d) :
    ∃ e, IsCI e ∧ (∃ n ∈ I, FullOn (F n) e) ∧ ∀ n ∈ I, F n * (1 - e) = 0 := by
  classical
  let P (e : R) := ∃ n ∈ I, FullOn (F n) e
  have hdown (e f : R) (he : IsCI e) (hPe : P e) (hf : IsCI f) : P (e * f) := by
    rcases hPe with ⟨a, ha, hfull⟩
    exact ⟨a, ha, fun d hd hde h0 => hfull d hd
      (IsCI.le_trans' hde (by rw [mul_assoc, hf.comm e, ← mul_assoc, he.mul_self])) h0⟩
  have hjoin (S : Set R) (e : R) (hS : ∀ d ∈ S, IsCI d ∧ P d)
      (hpw : S.Pairwise (fun d d' => d * d' = 0)) (he : IsCI e)
      (hde : ∀ d ∈ S, d * e = d)
      (he0 : ∀ z, (∀ d ∈ S, z * d = 0) → z * e = 0) : P e := by
    let A (d : R) := if hd : d ∈ S then (hS d hd).2.choose else 0
    have hA {d : R} (hd : d ∈ S) : A d ∈ I ∧ FullOn (F (A d)) d := by
      simpa only [A, hd, ↓reduceDIte] using (hS d hd).2.choose_spec
    obtain ⟨a, ha⟩ := glue h S (fun d hd => (hS d hd).1) hpw A
    have hmem : a * e ∈ I := hI S e a (fun d hd => (hS d hd).1) he hde he0
      (fun d hd => by rw [ha d hd]; exact I.mul_mem_right _ _ (hA hd).1)
    refine ⟨a * e, hmem, fun f hf hfe h0 => ?_⟩
    have hf' : ∀ d ∈ S, f * d = 0 := by
      intro d hd
      have hdc := (hS d hd).1
      refine (hA hd).2 (f * d) (hf.mul hdc) (by rw [mul_assoc, hdc.mul_self]) ?_
      have hcut : F (A d) * d = F (a * e) * d := by
        rw [← hF _ _ hdc, ← ha d hd, ← hF _ _ hdc, mul_assoc, he.comm d, hde d hd]
      calc
        F (A d) * (f * d) = F (A d) * d * f := by rw [mul_assoc, hf.comm d]
        _ = 0 := by rw [hcut, mul_assoc, ← hf.comm d, ← mul_assoc, h0, zero_mul]
    exact hfe.symm.trans (he0 f hf')
  obtain ⟨e, he, hPe, hemax⟩ := exists_largest h P hdown hjoin
  refine ⟨e, he, hPe, fun a ha => ?_⟩
  by_contra hn
  obtain ⟨f, hf, hf0, hfe, hfull⟩ := exists_fullOn h he.one_sub hn
  have hff := hemax f hf ⟨a, ha, hfull⟩
  rw [mul_sub, mul_one, hff, sub_self] at hfe
  exact hf0 hfe.symm

abbrev pierceMk (M : Ideal (Subring.center R)) : R →+* R ⧸ pierceIdeal M := Ideal.Quotient.mk _

theorem pierceMk_ci_zero_or_one {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    {e : R} (he : IsCI e) : pierceMk M e = 0 ∨ pierceMk M e = 1 := by
  let ez : Subring.center R := ⟨e, Subring.mem_center_iff.mpr (fun r => (he.comm r).symm)⟩
  have hez : IsIdempotentElem ez := Subtype.ext he.mul_self
  by_cases hem : ez ∈ M
  · exact Or.inl (mk_eq_zero_of_mem hez hem)
  · exact Or.inr (mk_eq_one_of_notMem hM.isPrime hez hem)

theorem pierceMk_ne_zero_of_fullOn {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    {x e : R} (he : IsCI e) (hxe : FullOn x e) (he1 : pierceMk M e = 1) : pierceMk M x ≠ 0 := by
  have : Nontrivial (R ⧸ pierceIdeal M) := McCoyPierce.nontrivial_stalk hM
  intro hx
  obtain ⟨d, hd, hdm, hxd⟩ := exists_of_mk_eq_zero hM hx
  have hdc : IsCI (d : R) := ⟨hd.map (Subring.center R).subtype,
    fun r => (Subring.mem_center_iff.mp d.property r).symm⟩
  have hde : (d : R) * e = 0 := hxe _ (hdc.mul he) (by rw [mul_assoc, he.mul_self])
    (by rw [← mul_assoc, hxd, zero_mul])
  have hqd := mk_eq_one_of_notMem hM.isPrime hd hdm
  have h := congrArg (pierceMk M) hde
  rw [map_mul, hqd, he1, one_mul, map_zero] at h
  exact one_ne_zero h

theorem pierce_exists_mul_of_leftAnn_le (h : Hyp0 R) {M : Ideal (Subring.center R)}
    (hM : M.IsMaximal) {a b : R ⧸ pierceIdeal M}
    (hab : ∀ x, x * a = 0 → x * b = 0) : ∃ c, a * c = b := by
  obtain ⟨c, hc, _⟩ := pierce_exists_mul_of_two_relations h hM
    (x := a) (y := 0) (u := b) (v := 0)
    (fun x y hxy => by simp only [mul_zero, add_zero] at hxy ⊢; exact hab _ hxy)
  exact ⟨c, hc⟩

abbrev pierceImage (M : Ideal (Subring.center R)) (I : TwoSidedIdeal R) :
    TwoSidedIdeal (R ⧸ pierceIdeal M) := (I.asIdeal.map (pierceMk M)).toTwoSided

theorem mem_pierceImage (M : Ideal (Subring.center R)) (I : TwoSidedIdeal R) {z : R ⧸ pierceIdeal M} :
    z ∈ pierceImage M I ↔ ∃ x ∈ I, pierceMk M x = z :=
  Ideal.mem_toTwoSided.trans
    (Ideal.mem_map_iff_of_surjective (pierceMk M) Ideal.Quotient.mk_surjective)

theorem pierceImage_annL (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    (I : TwoSidedIdeal R) (hI : IsCentralClosed I) :
    pierceImage M (annL I) = annL (pierceImage M I) := by
  ext z
  constructor
  · rintro hz
    obtain ⟨x, hx, rfl⟩ := (mem_pierceImage M (annL I)).mp hz
    refine mem_annL.mpr fun n hn => ?_
    obtain ⟨a, ha, rfl⟩ := (mem_pierceImage M I).mp hn
    rw [← map_mul, (mem_annL.mp hx) a ha, map_zero]
  · intro hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨e, he, ⟨n, hnI, hn⟩, hvan⟩ := exists_maximal_product_support h I hI (x * ·)
      (fun a d hd => (mul_assoc _ _ _).symm)
    have hqe : pierceMk M e = 0 := by
      rcases pierceMk_ci_zero_or_one hM he with hq | hq
      · exact hq
      · have hb := (mem_annL.mp hz) (pierceMk M n) ((mem_pierceImage M I).mpr ⟨n, hnI, rfl⟩)
        exact (pierceMk_ne_zero_of_fullOn hM he hn hq (by rw [map_mul]; exact hb)).elim
    refine (mem_pierceImage M (annL I)).mpr ⟨x * (1 - e), mem_annL.mpr (fun a ha => ?_), ?_⟩
    · rw [he.one_sub.mid, hvan a ha]
    · rw [map_mul, map_sub, map_one, hqe, sub_zero, mul_one]

theorem pierceImage_annR (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    (I : TwoSidedIdeal R) (hI : IsCentralClosed I) :
    pierceImage M (annR I) = annR (pierceImage M I) := by
  ext z
  constructor
  · rintro hz
    obtain ⟨x, hx, rfl⟩ := (mem_pierceImage M (annR I)).mp hz
    refine mem_annR.mpr fun n hn => ?_
    obtain ⟨a, ha, rfl⟩ := (mem_pierceImage M I).mp hn
    rw [← map_mul, (mem_annR.mp hx) a ha, map_zero]
  · intro hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨e, he, ⟨n, hnI, hn⟩, hvan⟩ := exists_maximal_product_support h I hI (· * x)
      (fun a d hd => hd.mid a x)
    have hqe : pierceMk M e = 0 := by
      rcases pierceMk_ci_zero_or_one hM he with hq | hq
      · exact hq
      · have hb := (mem_annR.mp hz) (pierceMk M n) ((mem_pierceImage M I).mpr ⟨n, hnI, rfl⟩)
        exact (pierceMk_ne_zero_of_fullOn hM he hn hq (by rw [map_mul]; exact hb)).elim
    refine (mem_pierceImage M (annR I)).mpr ⟨x * (1 - e), mem_annR.mpr (fun a ha => ?_), ?_⟩
    · rw [← mul_assoc, hvan a ha]
    · rw [map_mul, map_sub, map_one, hqe, sub_zero, mul_one]

end DartLean.PIDistribSI
