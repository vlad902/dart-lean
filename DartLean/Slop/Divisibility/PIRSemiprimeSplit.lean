module

public import DartLean.Slop.Localization.GoldieQuotient
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! # A semiprime left principal ideal ring is a finite product of prime rings

Jategaonkar, *Left Principal Ideal Rings*, Lecture Notes in Mathematics 123 (1970), Lemma II.4.9:
a semiprime left principal ideal ring is a finite direct sum of prime rings.  We prove it in the
**ideal-relative** form used by the `MP_13 P_66` chain (`exists_prime_split`): a two-sided,
proper, semiprime ideal `S` of a left PIR `R` is the intersection of finitely many pairwise
comaximal two-sided prime ideals `P i ⊇ S`.

## The argument

Instead of the block decomposition of the classical quotient ring `Q` used by Jategaonkar, we
split off one central idempotent at a time (`exists_centralIdempotent`).  Let `B` be a semiprime
left PIR which is not prime, `x B y = 0` with `x, y ≠ 0`.  Put `A = {a | a B y = 0}` (a two-sided
ideal containing `x`) and `T = {t | A B t = 0}` (a two-sided ideal containing `y`).  Semiprimeness
gives `A ∩ T = 0` and makes `A + T` an essential left ideal, so (Goldie) it contains a regular
element `c`; write `A + T = B d`.  Since `c = x' d` is a unit in `Q` and `Q` is Artinian, hence
Dedekind-finite, `d` is right-cancellable.  Write `d = u + t` (`u ∈ A`, `t ∈ T`) and `u = f d`.
Right-cancelling `d` and using semiprimeness once more shows that `f` is a central idempotent,
`f ∈ A`, `f T = 0`, `A f = f A = A`; so `f ≠ 0` (as `x = x f`) and `f ≠ 1` (as `f y = 0`).

Transporting to `R ⧸ S`, a non-prime semiprime `S` splits as `S = S₁ ∩ S₂` with `S₁ + S₂ = R`,
`S ⊊ S₁, S₂`, each again semiprime; Noetherian induction on `S` finishes the proof.

## Main results

* `exists_centralIdempotent` — a semiprime, non-prime left PIR has a central idempotent `≠ 0, 1`.
* `exists_prime_split` — LNM II.4.9, relative form.
-/

namespace DartLean

namespace PIRSemiprimeSplit

open GoldieQuotient

section Absolute

variable {B : Type*} [Ring B]

/-- The left ideal `{a | a B y = 0}` (it is two-sided, see `mul_mem_lann`). -/
def lann (y : B) : Ideal B where
  carrier := {a | ∀ r, a * r * y = 0}
  add_mem' {a b} ha hb r := by
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [add_mul, add_mul, ha r, hb r, add_zero]
  zero_mem' r := by rw [zero_mul, zero_mul]
  smul_mem' c a ha r := by
    simp only [Set.mem_ofPred_eq] at ha
    rw [smul_eq_mul, mul_assoc c, mul_assoc c, ha r, mul_zero]

theorem mem_lann {y a : B} : a ∈ lann y ↔ ∀ r, a * r * y = 0 := Iff.rfl

theorem mul_mem_lann {y a : B} (ha : a ∈ lann y) (s : B) : a * s ∈ lann y := fun r => by
  rw [mul_assoc a s r]
  exact ha (s * r)

/-- The left ideal `{t | A B t = 0}` (it is two-sided, see `mul_mem_rann`). -/
def rann (A : Ideal B) : Ideal B where
  carrier := {t | ∀ a ∈ A, ∀ s, a * s * t = 0}
  add_mem' {t t'} ht ht' a ha s := by
    simp only [Set.mem_ofPred_eq] at ht ht'
    rw [mul_add, ht a ha s, ht' a ha s, add_zero]
  zero_mem' a _ s := mul_zero _
  smul_mem' c t ht a ha s := by
    simp only [Set.mem_ofPred_eq] at ht
    rw [smul_eq_mul, ← mul_assoc, mul_assoc a s c]
    exact ht a ha (s * c)

theorem mem_rann {A : Ideal B} {t : B} : t ∈ rann A ↔ ∀ a ∈ A, ∀ s, a * s * t = 0 := Iff.rfl

theorem mul_mem_rann {A : Ideal B} {t : B} (ht : t ∈ rann A) (s : B) : t * s ∈ rann A :=
  fun a ha s' => by rw [← mul_assoc, ht a ha s', zero_mul]

/-- In a semiprime left Noetherian ring, if `x * d` is regular then `d` is right-cancellable:
`x * d` is a unit of the (Artinian, hence Dedekind-finite) classical left quotient ring `Q`, so
`d` has a left inverse there, hence is a unit of `Q`. -/
theorem eq_zero_of_mul_eq_zero_of_mul_mem [IsNoetherianRing B]
    (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) {c x d : B}
    (hc : c ∈ nonZeroDivisors B) (hcd : x * d = c) {z : B} (hz : z * d = 0) : z = 0 := by
  have := oreSet hsemi
  have := isArtinianRing hsemi
  obtain ⟨v, hv⟩ := isUnit_ι (⟨c, hc⟩ : nonZeroDivisors B)
  have h1 : (↑v⁻¹ * ι x) * ι d = 1 := by
    rw [mul_assoc, ← map_mul, hcd]
    change _ * ι ((⟨c, hc⟩ : nonZeroDivisors B) : B) = 1
    rw [← hv]
    exact v.inv_mul
  have h2 : ι d * (↑v⁻¹ * ι x) = 1 := mul_eq_one_symm h1
  apply ι_injective (B := B)
  rw [map_zero]
  calc ι z = ι z * (ι d * (↑v⁻¹ * ι x)) := by rw [h2, mul_one]
    _ = ι (z * d) * (↑v⁻¹ * ι x) := by rw [map_mul, mul_assoc]
    _ = 0 := by rw [hz, map_zero, zero_mul]

/-- **Splitting off a central idempotent** (the heart of LNM II.4.9): a semiprime left principal
ideal ring which is not prime (`x B y = 0` with `x, y ≠ 0`) has a central idempotent `f ≠ 0, 1`. -/
theorem exists_centralIdempotent [IsPrincipalIdealRing B]
    (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) {x y : B} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ∀ r, x * r * y = 0) :
    ∃ f : B, f * f = f ∧ (∀ b, f * b = b * f) ∧ f ≠ 0 ∧ f ≠ 1 := by
  set A := lann y with hAdef
  set T := rann A with hTdef
  have hyT : y ∈ T := fun a ha s => ha s
  have hxA : x ∈ A := hxy
  have hAT : ∀ a ∈ A, ∀ t ∈ T, a * t = 0 := fun a ha t ht => by
    simpa using ht a ha 1
  have hinter : ∀ z ∈ A, z ∈ T → z = 0 := fun z hzA hzT => hsemi z fun r => hzT z hzA r
  have hTA : ∀ t ∈ T, ∀ a ∈ A, t * a = 0 := fun t ht a ha =>
    hinter _ (A.mul_mem_left t ha) (mul_mem_rann ht a)
  -- `A + T` is an essential left ideal
  have hess : IsEssential (A ⊔ T) := by
    intro K hK hKinf
    refine hK (eq_bot_iff.mpr fun l hl => ?_)
    have hdisj : ∀ z ∈ A ⊔ T, z ∈ K → z = 0 := fun z hz hzK => by
      have h : z ∈ (A ⊔ T) ⊓ K := ⟨hz, hzK⟩
      rw [hKinf] at h
      exact (Submodule.mem_bot _).mp h
    have htl : ∀ t ∈ T, t * l = 0 := fun t ht =>
      hdisj _ (Submodule.mem_sup_right (mul_mem_rann ht l)) (Ideal.mul_mem_left K t hl)
    have hlA : l ∈ A := fun r => hsemi _ fun s => by
      have h0 : y * s * l = 0 := htl _ (mul_mem_rann hyT s)
      calc l * r * y * s * (l * r * y) = l * r * (y * s * l) * r * y := by
            simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]
    exact (Submodule.mem_bot _).mpr (hdisj l (Submodule.mem_sup_left hlA) hl)
  obtain ⟨c, hcmem, hcreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi inferInstance hess
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (A ⊔ T)
  rw [hd, Submodule.mem_span_singleton] at hcmem
  obtain ⟨x', hx'⟩ := hcmem
  have hcancel : ∀ z, z * d = 0 → z = 0 := fun z hz =>
    eq_zero_of_mul_eq_zero_of_mul_mem hsemi hcreg hx' hz
  have hdmem : d ∈ A ⊔ T := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp hdmem
  have huD : u ∈ A ⊔ T := Submodule.mem_sup_left hu
  rw [hd, Submodule.mem_span_singleton] at huD
  obtain ⟨f, hf⟩ := huD
  rw [smul_eq_mul] at hf
  -- `T f = 0`
  have hTf : ∀ t' ∈ T, t' * f = 0 := fun t' ht' => hcancel _ (by rw [mul_assoc, hf, hTA t' ht' u hu])
  -- `f T = 0`
  have hfT : ∀ t' ∈ T, f * t' = 0 := fun t' ht' => hsemi _ fun r => by
    calc f * t' * r * (f * t') = f * (t' * r * f) * t' := by simp only [mul_assoc]
      _ = 0 := by rw [hTf _ (mul_mem_rann ht' r), mul_zero, zero_mul]
  have hfu : f * u = u := by
    calc f * u = f * u + f * t := by rw [hfT t ht, add_zero]
      _ = f * d := by rw [← mul_add, hut]
      _ = u := hf
  have hff : f * f = f :=
    sub_eq_zero.mp (hcancel _ (by rw [sub_mul, mul_assoc, hf, hfu, sub_self]))
  -- `a f = a` for `a ∈ A`
  have hAf : ∀ a ∈ A, a * f = a := fun a ha => by
    have h : (a - a * f) * d = 0 := by
      rw [sub_mul, mul_assoc, hf, ← hut, mul_add, hAT a ha t ht, add_zero, sub_self]
    exact (sub_eq_zero.mp (hcancel _ h)).symm
  -- `f a = a` for `a ∈ A`
  have hfA' : ∀ a ∈ A, f * a = a := fun a ha => by
    have h : a - f * a = 0 := hsemi _ fun r => by
      calc (a - f * a) * r * (a - f * a) = (1 - f) * (a * r - a * r * f) * a := by noncomm_ring
        _ = 0 := by rw [hAf _ (mul_mem_lann ha r), sub_self, mul_zero, zero_mul]
    exact (sub_eq_zero.mp h).symm
  have hfA : f ∈ A := fun r => by
    rw [mul_assoc]
    exact hfT _ (T.mul_mem_left r hyT)
  refine ⟨f, hff, fun b => ?_, fun h0 => hx ?_, fun h1 => hy ?_⟩
  · calc f * b = f * b * f := (hAf _ (mul_mem_lann hfA b)).symm
      _ = f * (b * f) := mul_assoc _ _ _
      _ = b * f := hfA' _ (A.mul_mem_left b hfA)
  · rw [← hAf x hxA, h0, mul_zero]
  · rw [← one_mul y, ← h1]
    exact hfT y hyT

end Absolute

section Relative

variable {R : Type*} [Ring R]

/-- The left ideal `{z | [z] g = 0}` of `R`, for `g ∈ R ⧸ S`. -/
def annMk (S : Ideal R) [S.IsTwoSided] (g : R ⧸ S) : Ideal R where
  carrier := {z | Ideal.Quotient.mk S z * g = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, add_mul] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] at hz ⊢
    rw [hz, mul_zero]

theorem mem_annMk {S : Ideal R} [S.IsTwoSided] {g : R ⧸ S} {z : R} :
    z ∈ annMk S g ↔ Ideal.Quotient.mk S z * g = 0 := Iff.rfl

theorem isTwoSided_annMk (S : Ideal R) [S.IsTwoSided] {g : R ⧸ S} (hg : ∀ b, g * b = b * g) :
    (annMk S g).IsTwoSided :=
  ⟨fun b {z} hz => by
    rw [mem_annMk] at hz ⊢
    rw [map_mul, mul_assoc, ← hg, ← mul_assoc, hz, zero_mul]⟩

theorem le_annMk (S : Ideal R) [S.IsTwoSided] (g : R ⧸ S) : S ≤ annMk S g := fun z hz => by
  rw [mem_annMk, (Ideal.Quotient.eq_zero_iff_mem).mpr hz, zero_mul]

/-- **One splitting step**, relative form: a semiprime two-sided ideal `S` of a left PIR which is
not prime is the intersection of two comaximal two-sided ideals strictly containing it. -/
theorem exists_split [IsPrincipalIdealRing R] (S : Ideal R) [S.IsTwoSided]
    (hsemi : ∀ x, (∀ r, x * r * x ∈ S) → x ∈ S) {x y : R} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : ∀ r, x * r * y ∈ S) :
    ∃ S₁ S₂ : Ideal R, S₁.IsTwoSided ∧ S₂.IsTwoSided ∧ S < S₁ ∧ S < S₂ ∧ S₁ ⊔ S₂ = ⊤ ∧
      S₁ ⊓ S₂ = S := by
  have := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk S) Ideal.Quotient.mk_surjective
  have hsemiB : ∀ a : R ⧸ S, (∀ r, a * r * a = 0) → a = 0 := by
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hsemi a fun r => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
      exact ha _
  have hxB : Ideal.Quotient.mk S x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hyB : Ideal.Quotient.mk S y ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hxyB : ∀ r, Ideal.Quotient.mk S x * r * Ideal.Quotient.mk S y = 0 := by
    intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hxy r
  obtain ⟨f, hff, hfc, hf0, hf1⟩ := exists_centralIdempotent hsemiB hxB hyB hxyB
  obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective f
  set f := Ideal.Quotient.mk S f₀ with hfdef
  have hgc : ∀ b, (1 - f) * b = b * (1 - f) := fun b => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hfc]
  have := isTwoSided_annMk S hfc
  have := isTwoSided_annMk S hgc
  have hmem1 : (1 - f₀) ∈ annMk S f := by
    rw [mem_annMk, map_sub, map_one, sub_mul, one_mul, hff, sub_self]
  have hmem2 : f₀ ∈ annMk S (1 - f) := by
    rw [mem_annMk, mul_sub, mul_one, hff, sub_self]
  refine ⟨annMk S f, annMk S (1 - f), inferInstance, inferInstance,
    IsConcreteLE.lt_iff_le_and_exists.mpr ⟨le_annMk S _, 1 - f₀, hmem1, ?_⟩,
    IsConcreteLE.lt_iff_le_and_exists.mpr ⟨le_annMk S _, f₀, hmem2, ?_⟩, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact fun h => hf1 h.symm
  · rwa [← Ideal.Quotient.eq_zero_iff_mem]
  · rw [Ideal.eq_top_iff_one, ← sub_add_cancel (1 : R) f₀]
    exact Submodule.add_mem_sup hmem1 hmem2
  · refine le_antisymm (fun z hz => ?_) (le_inf (le_annMk S _) (le_annMk S _))
    have hz1 : Ideal.Quotient.mk S z * f = 0 := (Submodule.mem_inf.mp hz).1
    have hz2 : Ideal.Quotient.mk S z * (1 - f) = 0 := (Submodule.mem_inf.mp hz).2
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    calc Ideal.Quotient.mk S z = Ideal.Quotient.mk S z * f + Ideal.Quotient.mk S z * (1 - f) := by
          rw [← mul_add, add_sub_cancel, mul_one]
      _ = 0 := by rw [hz1, hz2, add_zero]

/-- Semiprimeness passes to the factors of a comaximal splitting `S = S₁ ∩ S₂`. -/
theorem semiprime_of_sup_eq_top {S S₁ S₂ : Ideal R} [S₁.IsTwoSided] [S₂.IsTwoSided]
    (hsemi : ∀ x, (∀ r, x * r * x ∈ S) → x ∈ S) (hsup : S₁ ⊔ S₂ = ⊤) (hinf : S₁ ⊓ S₂ = S) :
    ∀ x, (∀ r, x * r * x ∈ S₁) → x ∈ S₁ := by
  intro x hx
  have h1 : (1 : R) ∈ S₁ ⊔ S₂ := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨e', he', e, he, hee⟩ := Submodule.mem_sup.mp h1
  have hxe : x * e ∈ S := by
    apply hsemi
    intro r
    rw [← hinf]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have h := Ideal.mul_mem_right e S₁ (hx (e * r))
      simpa only [mul_assoc] using h
    · have h : x * (e * (r * (x * e))) ∈ S₂ :=
        S₂.mul_mem_left x (Ideal.mul_mem_right _ S₂ he)
      simpa only [mul_assoc] using h
  have hxe' : x * e ∈ S₁ := by
    rw [← hinf] at hxe
    exact (Submodule.mem_inf.mp hxe).1
  have hx' : x = x * e' + x * e := by rw [← mul_add, hee, mul_one]
  rw [hx']
  exact S₁.add_mem (S₁.mul_mem_left x he') hxe'

/-- **LNM II.4.9**, relative form with an arbitrary finite index type. -/
theorem exists_prime_split_fintype [IsPrincipalIdealRing R] (S : Ideal R) [S.IsTwoSided]
    (hS : S ≠ ⊤) (hsemi : ∀ x, (∀ r, x * r * x ∈ S) → x ∈ S) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Ideal R), (∀ i, (P i).IsTwoSided) ∧
      (∀ i, S ≤ P i) ∧ (∀ i, P i ≠ ⊤) ∧
      (∀ i, ∀ x y, (∀ r, x * r * y ∈ P i) → x ∈ P i ∨ y ∈ P i) ∧
      (∀ i j, i ≠ j → P i ⊔ P j = ⊤) ∧ (⨅ i, P i) = S := by
  have : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  suffices H : ∀ S : Ideal R, S.IsTwoSided → S ≠ ⊤ → (∀ x, (∀ r, x * r * x ∈ S) → x ∈ S) →
      ∃ (ι : Type) (_ : Fintype ι) (P : ι → Ideal R), (∀ i, (P i).IsTwoSided) ∧
        (∀ i, S ≤ P i) ∧ (∀ i, P i ≠ ⊤) ∧
        (∀ i, ∀ x y, (∀ r, x * r * y ∈ P i) → x ∈ P i ∨ y ∈ P i) ∧
        (∀ i j, i ≠ j → P i ⊔ P j = ⊤) ∧ (⨅ i, P i) = S from
    H S inferInstance hS hsemi
  intro S
  induction S using WellFoundedGT.induction with
  | _ S ih =>
  intro hS2 hS hsemi
  by_cases hprime : ∀ x y, (∀ r, x * r * y ∈ S) → x ∈ S ∨ y ∈ S
  · exact ⟨Unit, inferInstance, fun _ => S, fun _ => hS2, fun _ => le_rfl, fun _ => hS,
      fun _ => hprime, fun i j hij => absurd (Subsingleton.elim i j) hij, iInf_const⟩
  push Not at hprime
  obtain ⟨x, y, hxy, hx, hy⟩ := hprime
  obtain ⟨S₁, S₂, h1, h2, hlt1, hlt2, hsup, hinf⟩ := exists_split S hsemi hx hy hxy
  have hsemi1 := semiprime_of_sup_eq_top hsemi hsup hinf
  have hsemi2 := semiprime_of_sup_eq_top (S₁ := S₂) (S₂ := S₁) hsemi (by rwa [sup_comm])
    (by rwa [inf_comm])
  have hne1 : S₁ ≠ ⊤ := fun htop => by
    rw [htop, top_inf_eq] at hinf
    exact hlt2.ne hinf.symm
  have hne2 : S₂ ≠ ⊤ := fun htop => by
    rw [htop, inf_top_eq] at hinf
    exact hlt1.ne hinf.symm
  obtain ⟨ι₁, _, P₁, t1, le1, ne1, pr1, cm1, inf1⟩ := ih S₁ hlt1 h1 hne1 hsemi1
  obtain ⟨ι₂, _, P₂, t2, le2, ne2, pr2, cm2, inf2⟩ := ih S₂ hlt2 h2 hne2 hsemi2
  have hcross : ∀ i j, P₁ i ⊔ P₂ j = ⊤ := fun i j =>
    eq_top_iff.mpr (hsup ▸ sup_le_sup (le1 i) (le2 j))
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim P₁ P₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact t1 i
    · exact t2 i
  · rintro (i | i)
    · exact hlt1.le.trans (le1 i)
    · exact hlt2.le.trans (le2 i)
  · rintro (i | i)
    · exact ne1 i
    · exact ne2 i
  · rintro (i | i)
    · exact pr1 i
    · exact pr2 i
  · rintro (i | i) (j | j) hij
    · exact cm1 i j fun h => hij (congrArg Sum.inl h)
    · exact hcross i j
    · exact (sup_comm _ _).trans (hcross j i)
    · exact cm2 i j fun h => hij (congrArg Sum.inr h)
  · rw [iInf_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [inf1, inf2, hinf]

/-- **LNM II.4.9** (Jategaonkar, *Left Principal Ideal Rings*, LNM 123, Lemma II.4.9), relative
form: a proper semiprime two-sided ideal `S` of a left principal ideal ring is the intersection of
finitely many pairwise comaximal two-sided prime ideals containing it.  Equivalently
`R ⧸ S ≅ ∏ R ⧸ P i` is a finite product of prime rings. -/
theorem exists_prime_split [IsPrincipalIdealRing R] (S : Ideal R) [S.IsTwoSided]
    (hS : S ≠ ⊤) (hsemi : ∀ x, (∀ r, x * r * x ∈ S) → x ∈ S) :
    ∃ (k : ℕ) (P : Fin k → Ideal R), (∀ i, (P i).IsTwoSided) ∧ (∀ i, S ≤ P i) ∧
      (∀ i, P i ≠ ⊤) ∧
      (∀ i, ∀ x y, (∀ r, x * r * y ∈ P i) → x ∈ P i ∨ y ∈ P i) ∧
      (∀ i j, i ≠ j → P i ⊔ P j = ⊤) ∧ (⨅ i, P i) = S := by
  obtain ⟨ι, _, P, h1, h2, h3, h4, h5, h6⟩ := exists_prime_split_fintype S hS hsemi
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => P (e.symm i), fun i => h1 _, fun i => h2 _, fun i => h3 _,
    fun i => h4 _, fun i j hij => h5 _ _ fun h => hij (e.symm.injective h), ?_⟩
  rw [← h6]
  exact e.symm.iInf_comp

end Relative

end PIRSemiprimeSplit

end DartLean
