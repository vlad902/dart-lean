module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

namespace SkewLaurentNoetherian

/-! # Hilbert basis theorem for skew Laurent rings over a commutative Noetherian ring

For a commutative Noetherian ring `A` with an action of `ℤ` by ring automorphisms, the skew
Laurent ring `A[x, x⁻¹; σ] = SkewMonoidAlgebra A (Multiplicative ℤ)` is left and right
Noetherian (`isNoetherianRing`, `isNoetherianRing_op`).  The proof is the classical
leading-coefficient argument: for a one-sided ideal `I`, `lc_n(I) ⊆ A` is the set of
coefficients at `x⁰` of elements of `I` supported in `[-n, 0]`.  These are ideals of `A`,
monotone in `n` and in `I`, and `I ⊆ J` with `lc_n(I) = lc_n(J)` for all `n` forces `I = J`
(induction on the support width, shifting by the unit `x`).  A doubly-indexed ascending family of
ideals of a Noetherian ring stabilises uniformly (`exists_stable_of_monotone₂`).

Also `isNoetherianRing_of_ringHom_span`: a ring which is finitely generated as a left module over
a left Noetherian ring (via a ring map) is left Noetherian.
-/

/-- A ring `B` that is finitely generated as a left module over a left Noetherian ring `A`, via
a ring homomorphism `φ : A → B`, is left Noetherian. -/
theorem isNoetherianRing_of_ringHom_span {A B ι : Type*} [Ring A] [Ring B] [Fintype ι]
    [IsNoetherianRing A] (φ : A →+* B) (t : ι → B)
    (hs : ∀ b : B, ∃ c : ι → A, b = ∑ i, φ (c i) * t i) : IsNoetherianRing B := by
  let _ : Module A B := Module.compHom B φ
  have : IsScalarTower A B B := ⟨fun a b c => mul_assoc (φ a) b c⟩
  have : Module.Finite A B := by
    classical
    refine ⟨⟨Finset.univ.image t, ?_⟩⟩
    rw [eq_top_iff]
    intro b _
    obtain ⟨c, rfl⟩ := hs b
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (c i)
      (Submodule.subset_span (by simp))
  have : IsNoetherian A B := isNoetherian_of_isNoetherianRing_of_finite A B
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower A inferInstance)

/-- A family of ideals of a Noetherian ring, ascending in both indices, stabilises uniformly in
the first index. -/
theorem exists_stable_of_monotone₂ {A : Type*} [CommRing A] [IsNoetherianRing A]
    (F : ℕ → ℕ → Ideal A) (hm : ∀ n, Monotone fun m => F m n) (hn : ∀ m, Monotone (F m)) :
    ∃ M, ∀ m, M ≤ m → ∀ n, F m n = F M n := by
  obtain ⟨_, ⟨⟨M₀, N₀⟩, rfl⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := A) (M := A)).mpr inferInstance
      (Set.range fun p : ℕ × ℕ => F p.1 p.2) ⟨F 0 0, ⟨0, 0⟩, rfl⟩
  have hstab : ∀ n, ∃ M, ∀ m, M ≤ m → F M n = F m n := fun n =>
    (monotone_stabilizes_iff_noetherian (R := A) (M := A)).mpr inferInstance
      ⟨fun m => F m n, hm n⟩
  choose Mf hMf using hstab
  have big : ∀ m, M₀ ≤ m → ∀ n, N₀ ≤ n → F m n = F M₀ N₀ := by
    intro m hm' n hn'
    have hle : F M₀ N₀ ≤ F m n := (hm N₀ hm').trans (hn m hn')
    exact (eq_of_le_of_not_lt hle (hmax _ ⟨⟨m, n⟩, rfl⟩)).symm
  refine ⟨M₀ + ∑ n ∈ Finset.range N₀, Mf n, fun m hm' n => ?_⟩
  rcases le_or_gt N₀ n with h | h
  · rw [big m (by omega) n h, big _ (by omega) n h]
  · have hle : Mf n ≤ ∑ n ∈ Finset.range N₀, Mf n :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    rw [← hMf n m (by omega)]
    exact hMf n _ (by omega)

variable {A : Type*} [CommRing A] [MulSemiringAction (Multiplicative ℤ) A]

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma coeff_add' (f g : SkewMonoidAlgebra A (Multiplicative ℤ)) (a : Multiplicative ℤ) :
    (f + g).coeff a = f.coeff a + g.coeff a := by
  rw [coeff_add, Finsupp.add_apply]

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma coeff_sub' (f g : SkewMonoidAlgebra A (Multiplicative ℤ)) (a : Multiplicative ℤ) :
    (f - g).coeff a = f.coeff a - g.coeff a := by
  rw [coeff_sub, Finsupp.sub_apply]

/-- `f` is supported in `[-n, 0]`. -/
def Bnd (n : ℕ) (f : SkewMonoidAlgebra A (Multiplicative ℤ)) : Prop :=
  ∀ m : ℤ, f.coeff (ofAdd m) ≠ 0 → -(n : ℤ) ≤ m ∧ m ≤ 0

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma bnd_zero (n : ℕ) : Bnd n (0 : SkewMonoidAlgebra A (Multiplicative ℤ)) := by
  intro m hm; simp at hm

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma Bnd.add {n : ℕ} {f g : SkewMonoidAlgebra A (Multiplicative ℤ)} (hf : Bnd n f)
    (hg : Bnd n g) : Bnd n (f + g) := by
  intro m hm
  by_cases h : f.coeff (ofAdd m) = 0
  · rw [coeff_add', h, zero_add] at hm; exact hg m hm
  · exact hf m h

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma Bnd.sub {n : ℕ} {f g : SkewMonoidAlgebra A (Multiplicative ℤ)} (hf : Bnd n f)
    (hg : Bnd n g) : Bnd n (f - g) := by
  intro m hm
  by_cases h : f.coeff (ofAdd m) = 0
  · rw [coeff_sub', h, zero_sub, neg_ne_zero] at hm; exact hg m hm
  · exact hf m h

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma Bnd.mono {n n' : ℕ} (h : n ≤ n') {f : SkewMonoidAlgebra A (Multiplicative ℤ)}
    (hf : Bnd n f) : Bnd n' f := fun m hm => by
  have := hf m hm; omega

omit [MulSemiringAction (Multiplicative ℤ) A] in
lemma exists_bound (g : SkewMonoidAlgebra A (Multiplicative ℤ)) :
    ∃ N : ℕ, ∀ m : ℤ, g.coeff (ofAdd m) ≠ 0 → -(N : ℤ) ≤ m ∧ m ≤ N := by
  refine ⟨g.support.sup fun a => (toAdd a).natAbs, fun m hm => ?_⟩
  have hmem : ofAdd m ∈ g.support := mem_support_iff.mpr hm
  have hle : (toAdd (ofAdd m)).natAbs ≤ g.support.sup fun a => (toAdd a).natAbs :=
    Finset.le_sup (f := fun a => (toAdd a).natAbs) hmem
  rw [toAdd_ofAdd] at hle
  have hle' : (m.natAbs : ℤ) ≤ ((g.support.sup fun a => (toAdd a).natAbs : ℕ) : ℤ) := by
    exact_mod_cast hle
  rcases Int.natAbs_eq m with h | h <;> constructor <;> omega

omit [MulSemiringAction (Multiplicative ℤ) A] in
/-- **Core of the Hilbert basis argument.**  `I ⊆ J` additive subgroups closed under a shift
`sh` (support `+1`) and its inverse `sh'`; if every coefficient at `x⁰` of an element of `J`
supported in `[-n, 0]` is realised by an element of `I` supported in `[-n, 0]`, then `J ⊆ I`. -/
theorem mem_of_lc {I J : AddSubgroup (SkewMonoidAlgebra A (Multiplicative ℤ))} (hIJ : I ≤ J)
    (sh sh' : SkewMonoidAlgebra A (Multiplicative ℤ) → SkewMonoidAlgebra A (Multiplicative ℤ))
    (hshI : ∀ f ∈ I, sh f ∈ I) (hshJ : ∀ f ∈ J, sh f ∈ J)
    (hsh'I : ∀ f ∈ I, sh' f ∈ I) (hsh'J : ∀ f ∈ J, sh' f ∈ J)
    (hinv : ∀ f, sh' (sh f) = f) (hinv' : ∀ f, sh (sh' f) = f)
    (hco : ∀ f m, (sh f).coeff (ofAdd m) = 0 ↔ f.coeff (ofAdd (m - 1)) = 0)
    (hlc : ∀ n g, g ∈ J → Bnd n g → ∃ f ∈ I, Bnd n f ∧ f.coeff 1 = g.coeff 1) :
    ∀ g ∈ J, g ∈ I := by
  -- supported in `[-n, 0]`
  have step1 : ∀ n : ℕ, ∀ g ∈ J, Bnd n g → g ∈ I := by
    intro n
    induction n with
    | zero =>
      intro g hg hb
      obtain ⟨f, hf, hbf, hc⟩ := hlc 0 g hg hb
      have : g - f = 0 := by
        apply SkewMonoidAlgebra.ext
        intro a
        rw [coeff_zero, Finsupp.zero_apply]
        by_contra hne
        have := (hb.sub hbf) (toAdd a) hne
        have ha : a = 1 := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_one]; omega
        subst ha
        exact hne (by rw [coeff_sub', hc, sub_self])
      rw [sub_eq_zero.mp this]; exact hf
    | succ n ih =>
      intro g hg hb
      obtain ⟨f, hf, hbf, hc⟩ := hlc (n + 1) g hg hb
      set d := g - f with hd
      have hdJ : d ∈ J := J.sub_mem hg (hIJ hf)
      have hbd : Bnd (n + 1) d := hb.sub hbf
      have hd0 : d.coeff (ofAdd 0) = 0 := by
        rw [ofAdd_zero, hd, coeff_sub', hc, sub_self]
      have hshb : Bnd n (sh d) := by
        intro m hm
        have h1 : d.coeff (ofAdd (m - 1)) ≠ 0 := fun h => hm ((hco d m).mpr h)
        have h2 := hbd (m - 1) h1
        have h3 : m - 1 ≠ 0 := fun h => h1 (by rw [h]; exact hd0)
        push_cast at h2
        omega
      have hdI : d ∈ I := by
        rw [← hinv d]; exact hsh'I _ (ih _ (hshJ d hdJ) hshb)
      have : g = d + f := by rw [hd, sub_add_cancel]
      rw [this]; exact I.add_mem hdI hf
  -- supported in `[-n, K]`
  have hco' : ∀ f m, (sh' f).coeff (ofAdd m) = 0 ↔ f.coeff (ofAdd (m + 1)) = 0 := by
    intro f m
    have := hco (sh' f) (m + 1)
    rw [hinv', add_sub_cancel_right] at this
    exact this.symm
  have step2 : ∀ K : ℕ, ∀ g ∈ J, ∀ n : ℕ,
      (∀ m : ℤ, g.coeff (ofAdd m) ≠ 0 → -(n : ℤ) ≤ m ∧ m ≤ K) → g ∈ I := by
    intro K
    induction K with
    | zero =>
      intro g hg n hb
      exact step1 n g hg fun m hm => by have := hb m hm; push_cast at this; omega
    | succ K ih =>
      intro g hg n hb
      have : sh' g ∈ I := by
        refine ih _ (hsh'J g hg) (n + 1) fun m hm => ?_
        have h1 : g.coeff (ofAdd (m + 1)) ≠ 0 := fun h => hm ((hco' g m).mpr h)
        have := hb _ h1
        push_cast at this ⊢
        omega
      rw [← hinv' g]; exact hshI _ this
  intro g hg
  obtain ⟨N, hN⟩ := exists_bound g
  exact step2 N g hg N hN

/-! ## Left ideals -/

/-- `lc_n(I)` for a left ideal `I`. -/
def lcL (I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))
    (SkewMonoidAlgebra A (Multiplicative ℤ))) (n : ℕ) : Ideal A where
  carrier := {c | ∃ f ∈ I, Bnd n f ∧ f.coeff 1 = c}
  zero_mem' := ⟨0, I.zero_mem, bnd_zero n, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hbf, rfl⟩ ⟨g, hg, hbg, rfl⟩
    exact ⟨f + g, I.add_mem hf hg, hbf.add hbg, coeff_add' _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, hbf, rfl⟩
    refine ⟨single 1 a * f, I.smul_mem (single 1 a) hf, ?_, ?_⟩
    · intro m hm
      simp only [coeff_single_mul, inv_one, one_mul, one_smul] at hm
      exact hbf m (right_ne_zero_of_mul hm)
    · simp [smul_eq_mul]

lemma lcL_mono_n (I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))
    (SkewMonoidAlgebra A (Multiplicative ℤ))) : Monotone (lcL I) := by
  intro n n' h c ⟨f, hf, hbf, hc⟩
  exact ⟨f, hf, hbf.mono h, hc⟩

lemma lcL_mono_I {I J : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))
    (SkewMonoidAlgebra A (Multiplicative ℤ))} (h : I ≤ J) (n : ℕ) : lcL I n ≤ lcL J n := by
  intro c ⟨f, hf, hbf, hc⟩
  exact ⟨f, h hf, hbf, hc⟩

lemma ofAdd_one_inv_mul (m : ℤ) :
    (ofAdd (1 : ℤ))⁻¹ * ofAdd m = ofAdd (m - 1) := by
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  omega

lemma mul_ofAdd_one_inv (m : ℤ) :
    ofAdd m * (ofAdd (1 : ℤ))⁻¹ = ofAdd (m - 1) := by
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  omega

lemma single_neg_one_mul_single_one :
    (single (ofAdd (-1 : ℤ)) (1 : A) : SkewMonoidAlgebra A (Multiplicative ℤ)) *
      single (ofAdd (1 : ℤ)) 1 = 1 := by
  rw [single_mul_single, smul_one, one_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
    single_one_one]

lemma single_one_mul_single_neg_one :
    (single (ofAdd (1 : ℤ)) (1 : A) : SkewMonoidAlgebra A (Multiplicative ℤ)) *
      single (ofAdd (-1 : ℤ)) 1 = 1 := by
  rw [single_mul_single, smul_one, one_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
    single_one_one]

/-- **Hilbert basis theorem, left**: a skew Laurent ring over a commutative Noetherian ring is
left Noetherian. -/
theorem isNoetherianRing [IsNoetherianRing A] :
    IsNoetherianRing (SkewMonoidAlgebra A (Multiplicative ℤ)) := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro I
  obtain ⟨M, hM⟩ := exists_stable_of_monotone₂ (fun m n => lcL (I m) n)
    (fun n _ _ hab => lcL_mono_I (I.monotone hab) n) (fun m => lcL_mono_n (I m))
  refine ⟨M, fun m hm => le_antisymm (I.monotone hm) ?_⟩
  intro g hg
  refine mem_of_lc (I := (I M).toAddSubgroup) (J := (I m).toAddSubgroup) (I.monotone hm)
    (fun f => single (ofAdd (1 : ℤ)) 1 * f) (fun f => single (ofAdd (-1 : ℤ)) 1 * f)
    (fun f hf => (I M).smul_mem _ hf) (fun f hf => (I m).smul_mem _ hf)
    (fun f hf => (I M).smul_mem _ hf) (fun f hf => (I m).smul_mem _ hf)
    (fun f => by rw [← mul_assoc, single_neg_one_mul_single_one, one_mul])
    (fun f => by rw [← mul_assoc, single_one_mul_single_neg_one, one_mul])
    (fun f k => by
      rw [coeff_single_mul, ofAdd_one_inv_mul, one_mul, smul_eq_zero_iff_eq])
    (fun n g hg hb => ?_) g hg
  have hc : g.coeff 1 ∈ lcL (I m) n := ⟨g, hg, hb, rfl⟩
  rw [hM m hm n] at hc
  obtain ⟨f, hf, hbf, hfc⟩ := hc
  exact ⟨f, hf, hbf, hfc⟩

/-! ## Right ideals -/

/-- `lc_n(I)` for a right ideal `I` (a left ideal of the opposite ring). -/
def lcR (I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ
    (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ) (n : ℕ) : Ideal A where
  carrier := {c | ∃ f, MulOpposite.op f ∈ I ∧ Bnd n f ∧ f.coeff 1 = c}
  zero_mem' := ⟨0, I.zero_mem, bnd_zero n, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hbf, rfl⟩ ⟨g, hg, hbg, rfl⟩
    exact ⟨f + g, I.add_mem hf hg, hbf.add hbg, coeff_add' _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, hbf, rfl⟩
    refine ⟨f * single 1 a, I.smul_mem (MulOpposite.op (single 1 a)) hf, ?_, ?_⟩
    · intro m hm
      simp only [coeff_mul_single, inv_one, mul_one] at hm
      exact hbf m (left_ne_zero_of_mul hm)
    · simp [coeff_mul_single, smul_eq_mul, mul_comm]

lemma lcR_mono_n (I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ
    (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ) : Monotone (lcR I) := by
  intro n n' h c ⟨f, hf, hbf, hc⟩
  exact ⟨f, hf, hbf.mono h, hc⟩

lemma lcR_mono_I {I J : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ
    (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ} (h : I ≤ J) (n : ℕ) :
    lcR I n ≤ lcR J n := by
  intro c ⟨f, hf, hbf, hc⟩
  exact ⟨f, h hf, hbf, hc⟩

/-- The additive subgroup of `L` underlying a right ideal. -/
noncomputable def pre (I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ
    (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ) :
    AddSubgroup (SkewMonoidAlgebra A (Multiplicative ℤ)) :=
  I.toAddSubgroup.comap (MulOpposite.opAddEquiv : SkewMonoidAlgebra A (Multiplicative ℤ) ≃+ _)

lemma mem_pre {I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ
    (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ} {f : SkewMonoidAlgebra A (Multiplicative ℤ)} :
    f ∈ pre I ↔ MulOpposite.op f ∈ I := Iff.rfl

lemma op_mul_single_mem {I : Submodule (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ
    (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ} {f : SkewMonoidAlgebra A (Multiplicative ℤ)}
    (hf : MulOpposite.op f ∈ I) (r : SkewMonoidAlgebra A (Multiplicative ℤ)) :
    MulOpposite.op (f * r) ∈ I :=
  I.smul_mem (MulOpposite.op r) hf

/-- **Hilbert basis theorem, right**: a skew Laurent ring over a commutative Noetherian ring is
right Noetherian. -/
theorem isNoetherianRing_op [IsNoetherianRing A] :
    IsNoetherianRing (SkewMonoidAlgebra A (Multiplicative ℤ))ᵐᵒᵖ := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro I
  obtain ⟨M, hM⟩ := exists_stable_of_monotone₂ (fun m n => lcR (I m) n)
    (fun n _ _ hab => lcR_mono_I (I.monotone hab) n) (fun m => lcR_mono_n (I m))
  refine ⟨M, fun m hm => le_antisymm (I.monotone hm) ?_⟩
  intro g hg
  have key := mem_of_lc (I := pre (I M)) (J := pre (I m))
    (fun f hf => I.monotone hm hf)
    (fun f => f * single (ofAdd (1 : ℤ)) 1) (fun f => f * single (ofAdd (-1 : ℤ)) 1)
    (fun f hf => op_mul_single_mem hf _) (fun f hf => op_mul_single_mem hf _)
    (fun f hf => op_mul_single_mem hf _) (fun f hf => op_mul_single_mem hf _)
    (fun f => by rw [mul_assoc, single_one_mul_single_neg_one, mul_one])
    (fun f => by rw [mul_assoc, single_neg_one_mul_single_one, mul_one])
    (fun f k => by rw [coeff_mul_single, mul_ofAdd_one_inv, smul_one, mul_one])
    (fun n g hg hb => by
      have hc : g.coeff 1 ∈ lcR (I m) n := ⟨g, hg, hb, rfl⟩
      rw [hM m hm n] at hc
      obtain ⟨f, hf, hbf, hfc⟩ := hc
      exact ⟨f, hf, hbf, hfc⟩)
    g.unop (by rw [mem_pre]; exact hg)
  exact key

end SkewLaurentNoetherian

end DartLean
