module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.CommutativeAlgebra.PrimeLocusIdempotentSplit
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.Idempotents

@[expose] public section

universe u

namespace DartLean

/-! # Product-ring helpers for the `MP_100001`–`MP_100003` facts

General facts about a binary product `A × B` of rings: atoms of product lattices, the left socle,
IBN and free modules, the regular locus of a product, polynomials over `A × B`, left ideals of the
form `I × 0` / `I × B`, and the corner of `A × B` at `(1, 0)`.
-/

namespace ProdRing

section Atoms

variable {α β : Type*} [PartialOrder α] [OrderBot α] [PartialOrder β] [OrderBot β]

/-- `(a, ⊥)` is an atom of `α × β` when `a` is an atom of `α`. -/
theorem isAtom_mk_bot {a : α} (ha : IsAtom a) : IsAtom ((a, ⊥) : α × β) := by
  refine ⟨fun h => ha.1 (congrArg Prod.fst h), fun q hq => ?_⟩
  have h2 : q.2 = ⊥ := le_bot_iff.1 hq.le.2
  have h1 : q.1 < a := lt_of_le_of_ne hq.le.1 fun h => hq.ne (Prod.ext h h2)
  exact Prod.ext (ha.2 _ h1) h2

/-- `(⊥, b)` is an atom of `α × β` when `b` is an atom of `β`. -/
theorem isAtom_bot_mk {b : β} (hb : IsAtom b) : IsAtom (((⊥ : α), b) : α × β) := by
  refine ⟨fun h => hb.1 (congrArg Prod.snd h), fun q hq => ?_⟩
  have h1 : q.1 = ⊥ := le_bot_iff.1 hq.le.1
  have h2 : q.2 < b := lt_of_le_of_ne hq.le.2 fun h => hq.ne (Prod.ext h1 h)
  exact Prod.ext h1 (hb.2 _ h2)

/-- An atom of `α × β` is an atom in one coordinate and `⊥` in the other. -/
theorem isAtom_prod_cases {p : α × β} (hp : IsAtom p) :
    (IsAtom p.1 ∧ p.2 = ⊥) ∨ (p.1 = ⊥ ∧ IsAtom p.2) := by
  by_cases h1 : p.1 = ⊥
  · refine Or.inr ⟨h1, fun h2 => hp.1 (Prod.ext h1 h2), fun b hb => ?_⟩
    have hlt : (((⊥ : α), b) : α × β) < p := by
      refine lt_of_le_of_ne ⟨h1 ▸ le_rfl, hb.le⟩ fun h => hb.ne ?_
      exact congrArg Prod.snd h
    exact congrArg Prod.snd (hp.2 _ hlt)
  · have hle : (p.1, (⊥ : β)) ≤ p := ⟨le_rfl, bot_le⟩
    have heq : (p.1, (⊥ : β)) = p :=
      (hp.le_iff.1 hle).resolve_left fun hc => h1 (congrArg Prod.fst hc)
    refine Or.inl ⟨⟨h1, fun a ha => ?_⟩, (congrArg Prod.snd heq).symm⟩
    have hlt : ((a, (⊥ : β)) : α × β) < p := by
      rw [← heq]
      exact Prod.mk_lt_mk_iff_left.2 ha
    exact congrArg Prod.fst (hp.2 _ hlt)

end Atoms

section IBN

variable {R : Type*} [Ring R]

/-- `Rⁿ ≅ Rᵐ` is stable under adding a free summand: `Rⁿ⁺ᵏ ≅ Rᵐ⁺ᵏ`. -/
theorem finEquiv_add_right {n m : ℕ} (e : (Fin n → R) ≃ₗ[R] (Fin m → R)) (k : ℕ) :
    Nonempty ((Fin (n + k) → R) ≃ₗ[R] (Fin (m + k) → R)) :=
  ⟨LinearEquiv.funCongrLeft R R finSumFinEquiv ≪≫ₗ
    LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) R R ≪≫ₗ
    e.prodCongr (LinearEquiv.refl R _) ≪≫ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin k) R R).symm ≪≫ₗ
    (LinearEquiv.funCongrLeft R R finSumFinEquiv).symm⟩

theorem finEquiv_cast {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (h : Nonempty ((Fin n → R) ≃ₗ[R] (Fin m → R))) :
    Nonempty ((Fin n' → R) ≃ₗ[R] (Fin m' → R)) := hn ▸ hm ▸ h

/-- From `Rⁿ ≅ Rⁿ⁺ᵈ`: `Rⁿ⁺ᵏ ≅ Rⁿ⁺ᵏ⁺ʲᵈ` for all `j`, `k`. -/
theorem finEquiv_iter {n d : ℕ} (e : (Fin n → R) ≃ₗ[R] (Fin (n + d) → R)) (k : ℕ) :
    ∀ j : ℕ, Nonempty ((Fin (n + k) → R) ≃ₗ[R] (Fin (n + k + j * d) → R))
  | 0 => finEquiv_cast rfl (by simp) ⟨LinearEquiv.refl R _⟩
  | j + 1 => by
    obtain ⟨f⟩ := finEquiv_iter e k j
    obtain ⟨g⟩ := finEquiv_add_right e (k + j * d)
    obtain ⟨g⟩ := finEquiv_cast (by ring) (by ring) ⟨g⟩ (n' := n + k + j * d)
      (m' := n + k + (j + 1) * d)
    exact ⟨f ≪≫ₗ g⟩

/-- A ring without IBN has `Rⁿ ≅ Rⁿ⁺ᵈ` for some `n` and some `d ≠ 0`. -/
theorem exists_finEquiv_of_not_ibn (h : ¬ InvariantBasisNumber R) :
    ∃ n d : ℕ, d ≠ 0 ∧ Nonempty ((Fin n → R) ≃ₗ[R] (Fin (n + d) → R)) := by
  rw [invariantBasisNumber_iff] at h
  push Not at h
  obtain ⟨n, m, e, hnm⟩ := h
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · exact ⟨n, m - n, by omega, finEquiv_cast rfl (by omega) ⟨e⟩⟩
  · exact ⟨m, n - m, by omega, finEquiv_cast rfl (by omega) ⟨e.symm⟩⟩

end IBN

variable {A B : Type u} [Ring A] [Ring B]

section Polynomial

open Polynomial

/-- The polynomial over `A × B` with coefficients `(p.coeff n, 0)`. -/
noncomputable def liftFst (B : Type u) [Ring B] (p : A[X]) : (A × B)[X] :=
  p.sum fun n a => monomial n ((a, 0) : A × B)

@[simp] theorem coeff_liftFst (p : A[X]) (n : ℕ) :
    (liftFst B p).coeff n = (p.coeff n, (0 : B)) := by
  simp only [liftFst, Polynomial.sum, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [mem_support_iff, not_not] at hn
    simp [hn]; rfl

theorem map_fst_liftFst (p : A[X]) : (liftFst B p).map (RingHom.fst A B) = p := by
  ext n; simp [coeff_map]

theorem map_snd_liftFst (p : A[X]) : (liftFst B p).map (RingHom.snd A B) = 0 := by
  ext n; simp [coeff_map]

/-- A polynomial over `A × B` vanishes iff both coordinate projections do. -/
theorem polynomial_eq_zero_of_maps {F : (A × B)[X]} (h1 : F.map (RingHom.fst A B) = 0)
    (h2 : F.map (RingHom.snd A B) = 0) : F = 0 := by
  ext n
  · simpa [coeff_map] using congrArg (fun p => p.coeff n) h1
  · simpa [coeff_map] using congrArg (fun p => p.coeff n) h2

end Polynomial

/-- **The left socle of a product is the product of the left socles.** -/
theorem socle_prod : Ring.socle (A × B) = (Ring.socle A).prod (Ring.socle B) := by
  apply le_antisymm
  · refine TauCeti.socle_le fun m hm => ?_
    rw [isSimpleModule_iff_isAtom] at hm
    have hm' := (Ideal.idealProdEquiv.isAtom_iff m).2 hm
    rw [Ideal.ideal_prod_eq m]
    rcases isAtom_prod_cases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Ideal.prod_mono (TauCeti.le_socle ((isSimpleModule_iff_isAtom).2 h1)) ?_
      change Ideal.map (RingHom.snd A B) m ≤ _
      rw [show Ideal.map (RingHom.snd A B) m = ⊥ from h2]
      exact bot_le
    · refine Ideal.prod_mono ?_ (TauCeti.le_socle ((isSimpleModule_iff_isAtom).2 h2))
      change Ideal.map (RingHom.fst A B) m ≤ _
      rw [show Ideal.map (RingHom.fst A B) m = ⊥ from h1]
      exact bot_le
  · rw [Ideal.ideal_prod_eq (Ring.socle (A × B))]
    refine Ideal.prod_mono (TauCeti.socle_le fun a ha => ?_) (TauCeti.socle_le fun b hb => ?_)
    · rw [isSimpleModule_iff_isAtom] at ha
      have hat : IsAtom (Ideal.prod a (⊥ : Ideal B)) := by
        rw [← Ideal.idealProdEquiv_symm_apply, OrderIso.isAtom_iff]
        exact isAtom_mk_bot ha
      calc a = Ideal.map (RingHom.fst A B) (Ideal.prod a ⊥) := (Ideal.map_fst_prod _ _).symm
        _ ≤ _ := Ideal.map_mono (TauCeti.le_socle ((isSimpleModule_iff_isAtom).2 hat))
    · rw [isSimpleModule_iff_isAtom] at hb
      have hat : IsAtom (Ideal.prod (⊥ : Ideal A) b) := by
        rw [← Ideal.idealProdEquiv_symm_apply, OrderIso.isAtom_iff]
        exact isAtom_bot_mk hb
      calc b = Ideal.map (RingHom.snd A B) (Ideal.prod ⊥ b) := (Ideal.map_snd_prod _ _).symm
        _ ≤ _ := Ideal.map_mono (TauCeti.le_socle ((isSimpleModule_iff_isAtom).2 hat))

/-- The projection of the left socle of `A × B` to `A` is the left socle of `A`. -/
theorem map_fst_socle : (Ring.socle (A × B)).map (RingHom.fst A B) = Ring.socle A := by
  rw [socle_prod, Ideal.map_fst_prod]

/-- Free modules over `A × B` split componentwise: linear equivalences `Aᶥ ≅ Aᵏ` and `Bᶥ ≅ Bᵏ`
give `(A × B)ᶥ ≅ (A × B)ᵏ`. -/
def piProdLinearEquiv {ι κ : Type*} (eA : (ι → A) ≃ₗ[A] (κ → A))
    (eB : (ι → B) ≃ₗ[B] (κ → B)) : (ι → A × B) ≃ₗ[A × B] (κ → A × B) where
  toFun x i := (eA (fun j => (x j).1) i, eB (fun j => (x j).2) i)
  invFun y j := (eA.symm (fun i => (y i).1) j, eB.symm (fun i => (y i).2) j)
  map_add' x y := by
    ext i
    · exact congrFun (eA.map_add (fun j => (x j).1) (fun j => (y j).1)) i
    · exact congrFun (eB.map_add (fun j => (x j).2) (fun j => (y j).2)) i
  map_smul' c x := by
    ext i
    · exact congrFun (eA.map_smul c.1 (fun j => (x j).1)) i
    · exact congrFun (eB.map_smul c.2 (fun j => (x j).2)) i
  left_inv x := by
    ext j
    · exact congrFun (eA.symm_apply_apply (fun j => (x j).1)) j
    · exact congrFun (eB.symm_apply_apply (fun j => (x j).2)) j
  right_inv y := by
    ext i
    · exact congrFun (eA.apply_symm_apply (fun i => (y i).1)) i
    · exact congrFun (eB.apply_symm_apply (fun i => (y i).2)) i

/-- A commutative product has commutative factors (first factor). -/
theorem isMulCommutative_fst (h : IsMulCommutative (A × B)) : IsMulCommutative A :=
  ⟨⟨fun a b => congrArg Prod.fst (h.is_comm.comm ((a, 0) : A × B) (b, 0))⟩⟩

/-- A commutative product has commutative factors (second factor). -/
theorem isMulCommutative_snd (h : IsMulCommutative (A × B)) : IsMulCommutative B :=
  ⟨⟨fun a b => congrArg Prod.snd (h.is_comm.comm ((0, a) : A × B) (0, b))⟩⟩

/-- If a nonempty open `U` lies in the regular locus of `C` and meets the image of `Spec D` under
a surjection `C ↠ D` with idempotent-complementary kernel, then `D` is J-0. -/
theorem exists_regular_open_of_idem {C D : Type u} [CommRing C] [CommRing D] {φ : C →+* D}
    (hφ : Function.Surjective φ) {e : C} (he : IsIdempotentElem e)
    (hker : RingHom.ker φ = Ideal.span {1 - e}) {U : Set (PrimeSpectrum C)} (hU : IsOpen U)
    (hsub : U ⊆ regularLocus C) {q : PrimeSpectrum D} (hq : PrimeSpectrum.comap φ q ∈ U) :
    ∃ V : Set (PrimeSpectrum D), IsOpen V ∧ V.Nonempty ∧ V ⊆ regularLocus D := by
  have hpre : PrimeSpectrum.comap φ ⁻¹' regularLocus C = regularLocus D :=
    IdemSplit.primeLocus_comap_preimage (Q := fun A _ => IsRegularLocalRing A)
      (fun e hA => by have := hA; exact _root_.IsRegularLocalRing.of_ringEquiv e) φ hφ he hker
  refine ⟨PrimeSpectrum.comap φ ⁻¹' U, hU.preimage (PrimeSpectrum.continuous_comap _), ⟨q, hq⟩,
    ?_⟩
  rw [← hpre]
  exact Set.preimage_mono hsub

theorem prod_bot_ne_bot {I : Ideal A} (hI : I ≠ ⊥) : Ideal.prod I (⊥ : Ideal B) ≠ ⊥ := by
  rw [Ne, Ideal.prod_eq_bot_iff]
  exact fun h => hI h.1

/-- `I × 0` is finitely generated when `I` is. -/
theorem fg_prod_bot {I : Ideal A} (hI : I.FG) : (Ideal.prod I (⊥ : Ideal B)).FG := by
  obtain ⟨s, hsf, hs⟩ := Submodule.fg_def.mp hI
  refine Submodule.fg_def.mpr ⟨(insert 0 s) ×ˢ {0}, (hsf.insert 0).prod (Set.finite_singleton _),
    ?_⟩
  change Ideal.span _ = _
  rw [Ideal.span_prod (by simp), Ideal.span_singleton_eq_bot.mpr rfl]
  congr 1
  rw [← hs, Ideal.span, Submodule.span_insert_zero]

/-- `I × B` is essential in `A × B` when `I` is essential in `A`. -/
theorem isEssential_prod_top {I : Ideal A} (hI : IsEssential I) :
    IsEssential (Ideal.prod I (⊤ : Ideal B)) := by
  intro K hK
  obtain ⟨⟨a, b⟩, hk, hne⟩ := Submodule.ne_bot_iff _ |>.mp hK
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun h => hne (by simp [h])
    have hspan : Ideal.span {a} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using ha
    obtain ⟨c, hc, hc0⟩ := Submodule.ne_bot_iff _ |>.mp (hI _ hspan)
    obtain ⟨hcI, hcs⟩ := Submodule.mem_inf.mp hc
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hcs
    refine (Submodule.ne_bot_iff _).mpr ⟨(r * a, 0), Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Ideal.mem_prod _ _).mpr ⟨hcI, Submodule.mem_top⟩
    · have := K.smul_mem ((r, 0) : A × B) hk
      simpa using this
    · simpa [Prod.ext_iff] using hc0
  · refine (Submodule.ne_bot_iff _).mpr ⟨(0, b), Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Ideal.mem_prod _ _).mpr ⟨I.zero_mem, Submodule.mem_top⟩
    · have := K.smul_mem ((0, 1) : A × B) hk
      simpa using this
    · simpa [Prod.ext_iff] using hb

theorem leftAnnihilator_prod_zero (X : Set A) :
    leftAnnihilator (X ×ˢ ({0} : Set B)) = Ideal.prod (leftAnnihilator X) (⊤ : Ideal B) := by
  ext ⟨r, s⟩
  simp only [mem_leftAnnihilator, Set.mem_prod, Set.mem_singleton_iff, Ideal.mem_prod,
    Submodule.mem_top, and_true, Prod.forall, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_zero, Prod.snd_zero]
  constructor
  · intro h x hx
    exact (h x 0 ⟨hx, rfl⟩).1
  · rintro h x y ⟨hx, rfl⟩
    exact ⟨h x hx, mul_zero s⟩

/-- An `A`-linear map on a left ideal `T` of `A`, viewed on a left ideal `T'` of `A × B` whose
elements have first coordinate in `T`, as `x ↦ (f x.1, 0)`. -/
def liftHom {T : Ideal A} (f : T →ₗ[A] A) (T' : Ideal (A × B)) (hT : ∀ x ∈ T', x.1 ∈ T) :
    T' →ₗ[A × B] A × B where
  toFun x := (f ⟨x.val.1, hT _ x.property⟩, 0)
  map_add' x y := by
    simp only [Submodule.coe_add, Prod.fst_add, Prod.mk_add_mk, add_zero]
    rw [← map_add]
    rfl
  map_smul' r x := by
    refine Prod.ext ?_ (by simp)
    exact f.map_smul r.1 ⟨x.val.1, hT _ x.property⟩

theorem range_liftHom {T : Ideal A} (f : T →ₗ[A] A) (T' : Ideal (A × B))
    (hT : ∀ x ∈ T', x.1 ∈ T) (hT' : ∀ x ∈ T, ((x, 0) : A × B) ∈ T') :
    LinearMap.range (liftHom f T' hT) = Ideal.prod (LinearMap.range f) (⊥ : Ideal B) := by
  ext ⟨a, b⟩
  simp only [LinearMap.mem_range, Ideal.mem_prod, Submodule.mem_bot]
  constructor
  · rintro ⟨x, hx⟩
    simp only [liftHom, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hx
    exact ⟨⟨_, hx.1⟩, hx.2.symm⟩
  · rintro ⟨⟨y, rfl⟩, rfl⟩
    exact ⟨⟨(y.val, 0), hT' _ y.property⟩, rfl⟩

/-- An extension of `liftHom f` to `A × B` restricts to an extension of `f` to `A`. -/
theorem extends_of_liftHom {T : Ideal A} (f : T →ₗ[A] A) (T' : Ideal (A × B))
    (hT : ∀ x ∈ T', x.1 ∈ T) (hT' : ∀ x ∈ T, ((x, 0) : A × B) ∈ T')
    (h : IdealHomExtension.Extends (liftHom f T' hT)) : IdealHomExtension.Extends f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨{ toFun := fun a => (g (a, 0)).1
            map_add' := fun a b => by
              rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero]
            map_smul' := fun r a => by
              have : ((r * a, 0) : A × B) = ((r, 0) : A × B) • (a, 0) := by simp
              simp only [smul_eq_mul, RingHom.id_apply]
              rw [this, map_smul, smul_eq_mul, Prod.fst_mul] }, fun x hx => ?_⟩
  exact congrArg Prod.fst (hg _ (hT' x hx))

theorem idealProdEquiv_prod (I : Ideal A) (J : Ideal B) :
    Ideal.idealProdEquiv (Ideal.prod I J) = (I, J) := by
  rw [← Ideal.idealProdEquiv_symm_apply, OrderIso.apply_symm_apply]

theorem prod_sup_prod (I I' : Ideal A) (J J' : Ideal B) :
    Ideal.prod I J ⊔ Ideal.prod I' J' = Ideal.prod (I ⊔ I') (J ⊔ J') := by
  rw [← Ideal.idealProdEquiv_symm_apply, ← Ideal.idealProdEquiv_symm_apply,
    ← Ideal.idealProdEquiv_symm_apply, ← OrderIso.map_sup, Prod.mk_sup_mk]

theorem prod_inf_prod (I I' : Ideal A) (J J' : Ideal B) :
    Ideal.prod I J ⊓ Ideal.prod I' J' = Ideal.prod (I ⊓ I') (J ⊓ J') := by
  rw [← Ideal.idealProdEquiv_symm_apply, ← Ideal.idealProdEquiv_symm_apply,
    ← Ideal.idealProdEquiv_symm_apply, ← OrderIso.map_inf, Prod.mk_inf_mk]

theorem span_singleton_mk_zero (a : A) :
    Ideal.span {((a, 0) : A × B)} = Ideal.prod (Ideal.span {a}) (⊥ : Ideal B) := by
  rw [← Set.singleton_prod_singleton, Ideal.span_prod (by simp),
    Ideal.span_singleton_eq_bot.mpr rfl]

/-- A complement of `I × J` in `A × B` projects to a complement of `I` in `A`. -/
theorem isCompl_fst {I : Ideal A} {J : Ideal B} {p : Ideal (A × B)}
    (h : IsCompl (Ideal.prod I J) p) : IsCompl I (Ideal.idealProdEquiv p).1 := by
  have := (Ideal.idealProdEquiv.isCompl_iff).mp h
  rw [idealProdEquiv_prod, Prod.isCompl_iff] at this
  exact this.1

/-- If `s` spans `M` over `A`, it spans `M` over `A × B` acting through `Prod.fst`. -/
theorem span_compHom_fst_eq_top (M : Type u) [AddCommGroup M] [Module A M] {s : Set M}
    (hs : Submodule.span A s = ⊤) :
    letI : Module (A × B) M := Module.compHom M (RingHom.fst A B)
    Submodule.span (A × B) s = ⊤ := by
  let _ : Module (A × B) M := Module.compHom M (RingHom.fst A B)
  rw [eq_top_iff]
  rintro m -
  have hm : m ∈ Submodule.span A s := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = ((a, (0 : B)) : A × B) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- Complementary left ideals of `A × B` project to complementary left ideals of `A`
(`Ideal.idealProdEquiv` is an order isomorphism onto `Ideal A × Ideal B`). -/
theorem isCompl_map_fst {D D' : Ideal (A × B)} (h : IsCompl D D') :
    IsCompl (D.map (RingHom.fst A B)) (D'.map (RingHom.fst A B)) :=
  (Prod.isCompl_iff.mp (Ideal.idealProdEquiv.isCompl_iff.mp h)).1

/-- A left ideal `D` of `A × B` contains `(d, 0)` for every `d` in its first projection. -/
theorem mk_zero_mem_of_mem_map_fst {D : Ideal (A × B)} {d : A}
    (hd : d ∈ D.map (RingHom.fst A B)) : ((d, 0) : A × B) ∈ D := by
  rw [Ideal.ideal_prod_eq D]
  exact (Ideal.mem_prod _ _).mpr ⟨hd, Submodule.zero_mem _⟩

/-- An `A`-isomorphism of left ideals `I ≅ D` gives an `A × B`-isomorphism
`I × 0 ≅ D × 0`. -/
def prodBotEquiv {I D : Ideal A} (g : I ≃ₗ[A] D) :
    (I.prod (⊥ : Ideal B)) ≃ₗ[A × B] (D.prod (⊥ : Ideal B)) where
  toFun x := ⟨((g ⟨x.val.1, ((Ideal.mem_prod _ _).mp x.property).1⟩ : A), 0),
    (Ideal.mem_prod _ _).mpr ⟨(g _).property, Submodule.zero_mem _⟩⟩
  invFun x := ⟨((g.symm ⟨x.val.1, ((Ideal.mem_prod _ _).mp x.property).1⟩ : A), 0),
    (Ideal.mem_prod _ _).mpr ⟨(g.symm _).property, Submodule.zero_mem _⟩⟩
  map_add' x y := by
    ext
    · simp only [Submodule.coe_add, Prod.fst_add]
      rw [← Submodule.coe_add, ← map_add]
      rfl
    · simp
  map_smul' r x := by
    ext
    · simp only [Submodule.coe_smul, smul_eq_mul, Prod.fst_mul, RingHom.id_apply]
      exact congrArg Subtype.val (g.map_smul r.1 ⟨x.val.1, ((Ideal.mem_prod _ _).mp x.property).1⟩)
    · simp
  left_inv x := by
    ext
    · simp
    · exact (((Ideal.mem_prod _ _).mp x.property).2 : x.val.2 ∈ (⊥ : Ideal B)).symm
  right_inv x := by
    ext
    · simp
    · exact (((Ideal.mem_prod _ _).mp x.property).2 : x.val.2 ∈ (⊥ : Ideal B)).symm

/-- The corner of `A × B` at `(1, 0)` is `A`. -/
def cornerFstEquiv (A B : Type u) [Ring A] [Ring B] (he : IsIdempotentElem ((1, 0) : A × B)) :
    he.Corner ≃+* A where
  toFun x := x.val.1
  invFun a := ⟨(a, 0), ⟨(a, 0), by simp⟩⟩
  left_inv x := by
    apply Subtype.ext
    have h := ((Subsemigroup.mem_corner_iff he).mp x.property).1
    refine Prod.ext rfl ?_
    have := congrArg Prod.snd h
    simp only [Prod.snd_mul, zero_mul] at this
    exact this
  right_inv a := rfl
  map_mul' x y := rfl
  map_add' x y := rfl

end ProdRing

end DartLean
