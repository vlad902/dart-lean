module

public import DartLean.Slop.Regular.Comparability
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.Regular.CleanContinuous

@[expose] public section

universe u

namespace DartLean

/-! # Goodearl: a prime regular self-injective ring is primitive

K. R. Goodearl, *Prime ideals in regular self-injective rings*, Canad. J. Math. **25** (1973)
829–839, **Corollary 16**, left-handed: a nontrivial prime, von Neumann regular, left
self-injective ring is left primitive (`P_74_left_of_prime`).

Goodearl derives Corollary 16 from Theorem 8 (the two-sided ideals are well-ordered), whose proof
uses injective hulls `E[α·xR]`, Bumby's Schröder–Bernstein theorem for injectives and Kaplansky's
cancellation (Prop. 13).  Only the *least* nonzero ideal is needed, and this file gets it by a
direct descent avoiding Bumby and Prop. 13:

* `comparable` — Lemma 5′: any two summands `R e`, `R f` are comparable (reduced to
  `Comparability.lean`'s disjoint case by splitting off the closure of `R e ∩ R f`).
* `descent` — if `f ∉ R h R` (`h ≠ 0`), take a maximal independent family `𝒜` of copies of `R h`
  in `R f` (Zorn), its closure `R e` and complement `R g ≲ R h`.  `𝒜` is infinite (else
  `f ∈ R h R`), and `copies_step` (pure cardinal arithmetic `τ + 1 = τ = τ·τ` plus extension of
  embeddings across essential extensions into injective modules) shows `|𝒜|` copies of `R f`
  embed in `R f` but `|𝒜|` copies of `R h` do not embed in `R h`.
* `exists_mem_twoSided` — so `bound (R x)` (least `c` with `c` copies of `R x` not embedding in
  `R x`) strictly drops along `x ∉ R h R`; a minimiser lies in every nonzero two-sided ideal.
* `P_74_left_of_prime` — the minimiser's idempotent `e` gives a maximal left ideal `⊇ R (1 - e)`
  with zero core (`PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot`).

Also reusable: `twoSided` (`R y R` as a left ideal) and `mem_twoSided_of_injective` (Lemma 4),
`isEssential_prod`, `isEssential_finsupp`, `exists_injective_extend`,
`sSupIndep_insert_of_disjoint`. -/

namespace GoodearlPrimitive

variable {R : Type u} [Ring R]

/-! ### The two-sided ideal `R y R`, as a left ideal -/

/-- The two-sided ideal `R y R`, packaged as the left ideal spanned by `y R`. -/
def twoSided (y : R) : Ideal R := Ideal.span (Set.range fun r : R => y * r)

theorem mul_mem_twoSided (y r : R) : y * r ∈ twoSided y := Ideal.subset_span ⟨r, rfl⟩

theorem self_mem_twoSided (y : R) : y ∈ twoSided y := by
  simpa using mul_mem_twoSided y 1

/-- `R y R` is closed under right multiplication. -/
theorem mem_twoSided_mul {y a : R} (ha : a ∈ twoSided y) (r : R) : a * r ∈ twoSided y := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, rfl⟩ := hz
    rw [mul_assoc]; exact mul_mem_twoSided y _
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ c ha

theorem span_le_twoSided {y a : R} (ha : a ∈ twoSided y) :
    (Ideal.span {a} : Ideal R) ≤ twoSided y := by
  rw [Ideal.span_le, Set.singleton_subset_iff]; exact ha

/-- **Maps out of `R a` land in `R y R`** when `a ∈ R y R` (regularity: `a = a w a`). -/
theorem map_mem_twoSided (hreg : IsVonNeumannRegular R) {y a : R} (ha : a ∈ twoSided y)
    (φ : (Ideal.span {a} : Ideal R) →ₗ[R] R) (z : Ideal.span {a}) : φ z ∈ twoSided y := by
  obtain ⟨w, hw⟩ := hreg a
  have haa : φ ⟨a, Ideal.mem_span_singleton_self a⟩ ∈ twoSided y := by
    have h1 : (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span {a}) =
        (a * w) • ⟨a, Ideal.mem_span_singleton_self a⟩ := by
      ext; change a = a * w * a; exact hw
    rw [h1, map_smul, smul_eq_mul, mul_assoc]
    exact mem_twoSided_mul ha _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp z.property
  have h2 : z = c • ⟨a, Ideal.mem_span_singleton_self a⟩ := by ext; exact hc.symm
  rw [h2, map_smul, smul_eq_mul]
  exact Submodule.smul_mem _ c haa

/-- **Goodearl 1973, Lemma 4 (the direction used)**: if `R x` embeds in a module `M` all of
whose maps to `R` land in `R y R`, and `R x` is injective, then `x ∈ R y R`. -/
theorem mem_twoSided_of_injective {y x : R} (hx : Module.Injective R (Ideal.span {x} : Ideal R))
    {M : Type u} [AddCommGroup M] [Module R M]
    (hM : ∀ (φ : M →ₗ[R] R) (m : M), φ m ∈ twoSided y)
    (ψ : (Ideal.span {x} : Ideal R) →ₗ[R] M) (hψ : Function.Injective ψ) : x ∈ twoSided y := by
  obtain ⟨π, hπ⟩ := Module.Injective.extension_property R _ _ _ ψ hψ LinearMap.id
  have := hM ((Ideal.span {x}).subtype ∘ₗ π) (ψ ⟨x, Ideal.mem_span_singleton_self x⟩)
  have h2 : π (ψ ⟨x, Ideal.mem_span_singleton_self x⟩) = ⟨x, Ideal.mem_span_singleton_self x⟩ :=
    LinearMap.congr_fun hπ _
  simpa [h2] using this

/-! ### Essential extensions -/

section Essential

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem exists_of_isEssential {N : Submodule R M} (h : IsEssential N) {x : M} (hx : x ≠ 0) :
    ∃ r : R, r • x ≠ 0 ∧ r • x ∈ N :=
  exists_smul_mem_of_isEssentialIn ⟨le_top, fun K _ hK => h K hK⟩ Submodule.mem_top hx

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- A product of essential submodules is essential. -/
theorem isEssential_prod {N : Submodule R M} {N' : Submodule R M'} (h : IsEssential N)
    (h' : IsEssential N') : IsEssential (N.prod N') := by
  refine DartLean.isEssential_of_forall_exists_smul fun ⟨m, m'⟩ hx => ?_
  by_cases hm : m = 0
  · subst hm
    have hm' : m' ≠ 0 := fun h0 => hx (by simp [h0])
    obtain ⟨r, hr0, hrN⟩ := exists_of_isEssential h' hm'
    exact ⟨r, fun hc => hr0 (congrArg Prod.snd hc), ⟨by simp, hrN⟩⟩
  obtain ⟨r, hr0, hrN⟩ := exists_of_isEssential h hm
  by_cases hrm' : r • m' = 0
  · exact ⟨r, fun hc => hr0 (congrArg Prod.fst hc), ⟨hrN, by simp [hrm']⟩⟩
  obtain ⟨s, hs0, hsN⟩ := exists_of_isEssential h' hrm'
  refine ⟨s * r, fun hc => hs0 ?_, ⟨?_, ?_⟩⟩
  · have := congrArg Prod.snd hc
    simpa [mul_smul] using this
  · change (s * r) • m ∈ N
    rw [mul_smul]; exact N.smul_mem s hrN
  · change (s * r) • m' ∈ N'
    rw [mul_smul]; exact hsN

/-- A (finitely supported) direct sum of copies of an essential submodule is essential. -/
theorem isEssential_finsupp {ι : Type*} {N : Submodule R M} (h : IsEssential N) :
    IsEssential (LinearMap.range (Finsupp.mapRange.linearMap (α := ι) N.subtype)) := by
  classical
  have key : ∀ v : ι →₀ M, v ≠ 0 → ∃ r : R, r • v ≠ 0 ∧ ∀ i, (r • v) i ∈ N := by
    intro v
    induction v using Finsupp.induction with
    | zero => intro h0; exact absurd rfl h0
    | single_add a m v ha hm ih =>
      intro _
      by_cases hv : v = 0
      · subst hv
        obtain ⟨r, hr0, hrN⟩ := exists_of_isEssential h hm
        refine ⟨r, fun hc => hr0 ?_, fun i => ?_⟩
        · have := congrArg (fun w => w a) hc; simpa using this
        · by_cases hi : i = a
          · subst hi; simpa using hrN
          · simp [Ne.symm hi]
      obtain ⟨r, hr0, hrN⟩ := ih hv
      have hva : v a = 0 := Finsupp.notMem_support_iff.mp ha
      by_cases hrm : r • m = 0
      · refine ⟨r, ?_, fun i => ?_⟩
        · rwa [smul_add, Finsupp.smul_single, hrm, Finsupp.single_zero, zero_add]
        · rw [smul_add, Finsupp.smul_single, hrm, Finsupp.single_zero, zero_add]; exact hrN i
      obtain ⟨s, hs0, hsN⟩ := exists_of_isEssential h hrm
      refine ⟨s * r, fun hc => hs0 ?_, fun i => ?_⟩
      · have := congrArg (fun w => w a) hc
        simpa [mul_smul, hva] using this
      · rw [mul_smul, smul_add, Finsupp.smul_single, smul_add, Finsupp.smul_single,
          Finsupp.add_apply]
        refine N.add_mem ?_ ?_
        · by_cases hi : i = a
          · subst hi; simpa using hsN
          · simp [Ne.symm hi]
        · simpa using N.smul_mem s (hrN i)
  refine DartLean.isEssential_of_forall_exists_smul fun v hv => ?_
  obtain ⟨r, hr0, hrN⟩ := key v hv
  refine ⟨r, hr0, ⟨Finsupp.ofSupportFinite (fun i => ⟨(r • v) i, hrN i⟩) ?_, ?_⟩⟩
  · refine (r • v).support.finite_toSet.subset fun i hi => ?_
    simp only [Function.mem_support, ne_eq] at hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hc; exact hi (Subtype.ext (by simpa using hc))
  · ext i; simp [Finsupp.ofSupportFinite_coe]

/-- **Extending an embedding across an essential extension into an injective module** keeps it
an embedding. -/
theorem exists_injective_extend {X Y Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Q] [Module R Q] (hQ : Module.Injective R Q) (i : X →ₗ[R] Y)
    (hi : Function.Injective i) (hess : IsEssential (LinearMap.range i)) (g : X →ₗ[R] Q)
    (hg : Function.Injective g) : ∃ h : Y →ₗ[R] Q, Function.Injective h := by
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R Q X Y i hi g
  refine ⟨h, ?_⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  apply hess _ hne
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  change h (i x) = 0 at hx
  have : g x = 0 := by rw [← hx, ← LinearMap.comp_apply, hh]
  rw [hg (this.trans g.map_zero.symm), map_zero]; exact Submodule.zero_mem _

end Essential

/-! ### General comparability in a prime regular left CS ring -/

section Comparability

/-- `e - e k` is an idempotent killing `k` on both sides, once `k e = k`. -/
theorem sub_mul_idem {e k : R} (he : IsIdempotentElem e) (hk : IsIdempotentElem k)
    (hke : k * e = k) :
    IsIdempotentElem (e - e * k) ∧ k * (e - e * k) = 0 ∧ (e - e * k) * k = 0 ∧
      (e - e * k) * e = e - e * k ∧ e * (e - e * k) = e - e * k := by
  have h1 : e * k * e = e * k := by rw [mul_assoc, hke]
  have h2 : e * k * k = e * k := by rw [mul_assoc, hk.eq]
  have h3 : e * e = e := he.eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (e - e * k) * (e - e * k) = e - e * k
    simp only [mul_sub, sub_mul, ← mul_assoc, h3, h1, h2]; abel
  · simp only [mul_sub, ← mul_assoc, hke, hk.eq, sub_self]
  · simp only [sub_mul, h2, sub_self]
  · simp only [sub_mul, h3, h1]
  · simp only [mul_sub, ← mul_assoc, h3]

/-- Gluing an isomorphism of common parts `R k` onto a comparison of the complements. -/
theorem glue_subiso {e f k a b : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hk : IsIdempotentElem k) (hke : k * e = k) (hkf : k * f = k)
    (ha1 : (e - e * k) * a = a) (ha2 : a * (f - f * k) = a) (hb : b * (e - e * k) = b)
    (hab : a * b = e - e * k) :
    ∃ A B : R, e * A = A ∧ A * f = A ∧ B * e = B ∧ A * B = e := by
  obtain ⟨-, -, hg'k, hg'e, heg'⟩ := sub_mul_idem he hk hke
  obtain ⟨-, -, hh'k, hh'f, -⟩ := sub_mul_idem hf hk hkf
  have hek : e * k * f = e * k := by rw [mul_assoc, hkf]
  have hekk : e * k * k = e * k := by rw [mul_assoc, hk.eq]
  have hfkf : f * k * f = f * k := by rw [mul_assoc, hkf]
  have hfkk : f * k * k = f * k := by rw [mul_assoc, hk.eq]
  -- `e k (f - f k) = 0`
  have hekh : e * k * (f - f * k) = 0 := by
    rw [mul_sub, hek, ← mul_assoc, hek, hekk, sub_self]
  -- `a f k = 0`
  have hafk : a * (f * k) = 0 := by
    calc a * (f * k) = (a * (f - f * k)) * (f * k) := by rw [ha2]
      _ = a * (((f - f * k) * f) * k) := by simp only [mul_assoc]
      _ = 0 := by rw [hh'f, hh'k, mul_zero]
  refine ⟨e * k + a, f * k + (f - f * k) * b, ?_, ?_, ?_, ?_⟩
  · rw [mul_add, ← mul_assoc, he.eq]
    conv_lhs => rw [← ha1, ← mul_assoc, heg']
    rw [ha1]
  · rw [add_mul, hek, ← ha2, mul_assoc, hh'f]
  · rw [add_mul, mul_assoc, hke, mul_assoc, ← hb, mul_assoc, hg'e]
  · rw [add_mul, mul_add, mul_add, ← mul_assoc (e * k) f k, hek, hekk, ← mul_assoc (e * k), hekh,
      zero_mul, hafk, ← mul_assoc a, ha2, hab]
    abel

/-- **Comparability** (Goodearl 1973, Lemma 5'; `VNRR` 9.15 for a prime ring): in a prime, von
Neumann regular, left CS, left nonsingular ring, of any two summands `R e`, `R f` one embeds in
the other (elementwise, as in `comparable_of_disjoint`).  Reduced to the disjoint case by
splitting off the closure `R k` of `R e ∩ R f`. -/
theorem comparable (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (∃ a b : R, e * a = a ∧ a * f = a ∧ b * e = b ∧ a * b = e) ∨
      (∃ a b : R, f * a = a ∧ a * e = a ∧ b * f = b ∧ a * b = f) := by
  obtain ⟨k, hk, hess⟩ := exists_idem_isEssentialIn hcs
    ((Ideal.span {e} : Ideal R) ⊓ Ideal.span {f})
  have hke : k * e = k := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
    (le_span_of_isEssentialIn hns hess he inf_le_left (Ideal.mem_span_singleton_self _))
  have hkf : k * f = k := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp
    (le_span_of_isEssentialIn hns hess hf inf_le_right (Ideal.mem_span_singleton_self _))
  obtain ⟨hg, -, hgk, hge, -⟩ := sub_mul_idem he hk hke
  obtain ⟨hh, -, hhk, hhf, -⟩ := sub_mul_idem hf hk hkf
  have hdisj : Disjoint (Ideal.span {e - e * k} : Ideal R) (Ideal.span {f - f * k}) := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hg] at hz1
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hh] at hz2
    have hze : z ∈ (Ideal.span {e} : Ideal R) := by
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self he, ← hz1, mul_assoc, hge]
    have hzf : z ∈ (Ideal.span {f} : Ideal R) := by
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self hf, ← hz2, mul_assoc, hhf]
    have hzk : z * k = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hk).mp (hess.le ⟨hze, hzf⟩)
    rw [← hzk, ← hz1, mul_assoc, hgk, mul_zero]
  rcases comparable_of_disjoint hreg hcs hns hprime hg hh hdisj with
    ⟨a, b, h1, h2, h3, h4⟩ | ⟨a, b, h1, h2, h3, h4⟩
  · exact Or.inl (glue_subiso he hf hk hke hkf h1 h2 h3 h4)
  · exact Or.inr (glue_subiso hf he hk hkf hke h1 h2 h3 h4)

end Comparability

/-! ### Goodearl's descent -/

section Descent

theorem sSupIndep_insert_of_disjoint {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {s : Set α} {a : α} (hs : sSupIndep s) (ha : a ∉ s) (hd : Disjoint a (sSup s)) :
    sSupIndep (insert a s) := by
  intro b hb
  rcases hb with rfl | hb
  · rwa [Set.insert_sdiff_self_of_notMem ha]
  · have hba : b ≠ a := fun h => ha (h ▸ hb)
    have heq : insert a s \ {b} = insert a (s \ {b}) := by
      ext c; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, fun h => hba (h ▸ h1)⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [heq, sSup_insert, sup_comm]
    refine (hs hb).disjoint_sup_right_of_disjoint_sup_left (hd.symm.mono_left ?_)
    exact sup_le (le_sSup hb) (sSup_le_sSup Set.sdiff_subset)

/-- `ι` copies of the left ideal `I` embed in `I`. -/
def Emb (ι : Type u) (I : Ideal R) : Prop :=
  ∃ φ : (ι →₀ I) →ₗ[R] I, Function.Injective φ

/-- **The cardinal bookkeeping of the descent.**  Let `D = ⊕_ι Y` (`ι` infinite) sit essentially
inside an injective module `E ≤ F`, and let `F ↪ E × Y`.  Then `ι` copies of `F` embed in `F`,
and if `ι` copies of `Y` embed in `Y` then so does `F`.  (Goodearl 1973, proof of Prop. 15:
`F ≅ E[τ Y]` with `τ = |ι|`.) -/
theorem copies_step {ι : Type u} [Infinite ι] {E Y F : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup Y] [Module R Y] [AddCommGroup F] [Module R F]
    (hE : Module.Injective R E) (hY : Module.Injective R Y)
    (j' : (ι →₀ Y) →ₗ[R] E) (hj'inj : Function.Injective j')
    (hj'ess : IsEssential (LinearMap.range j')) (κ : F →ₗ[R] E × Y) (hκ : Function.Injective κ)
    (incl : E →ₗ[R] F) (hincl : Function.Injective incl) :
    (∃ φ : (ι →₀ F) →ₗ[R] F, Function.Injective φ) ∧
      ((∃ Φ : (ι →₀ Y) →ₗ[R] Y, Function.Injective Φ) →
        ∃ χ : F →ₗ[R] Y, Function.Injective χ) := by
  have hc : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
  obtain ⟨eSum⟩ : Nonempty (ι ⊕ PUnit.{u + 1} ≃ ι) := Cardinal.eq.mp (by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_punit,
      Cardinal.add_one_eq hc])
  obtain ⟨eProd⟩ : Nonempty (ι × ι ≃ ι) := Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hc])
  set ρ : (ι →₀ Y) × Y →ₗ[R] E × Y := j'.prodMap LinearMap.id with hρdef
  have hρinj : Function.Injective ρ := fun p q hpq => by
    simp only [hρdef, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.injEq] at hpq
    exact Prod.ext (hj'inj hpq.1) hpq.2
  have hρess : IsEssential (LinearMap.range ρ) := by
    rw [hρdef, LinearMap.range_prodMap, LinearMap.range_id]
    exact isEssential_prod hj'ess isEssential_top
  set θ : ((ι →₀ Y) × Y) ≃ₗ[R] (ι →₀ Y) :=
    ((LinearEquiv.refl R (ι →₀ Y)).prodCongr
      (Finsupp.uniqueLinearEquiv R Y PUnit.unit).symm).trans
      ((Finsupp.sumFinsuppLEquivProdFinsupp R).symm.trans (Finsupp.domLCongr eSum)) with hθ
  constructor
  · set μ : (ι →₀ F) →ₗ[R] (ι →₀ E × Y) := Finsupp.mapRange.linearMap κ with hμ
    have hμinj : Function.Injective μ := fun v w hvw => by
      ext A : 1
      apply hκ
      have := congrArg (fun u => u A) hvw
      simpa [hμ] using this
    set ρF : (ι →₀ (ι →₀ Y) × Y) →ₗ[R] (ι →₀ E × Y) := Finsupp.mapRange.linearMap ρ with hρF
    have hρFinj : Function.Injective ρF := fun v w hvw => by
      ext A : 1
      apply hρinj
      have := congrArg (fun u => u A) hvw
      simpa [hρF] using this
    have hρFess : IsEssential (LinearMap.range ρF) := by
      refine IsEssential.mono ?_ (isEssential_finsupp (ι := ι) hρess)
      rintro _ ⟨w, rfl⟩
      refine ⟨Finsupp.mapRange.linearMap (LinearEquiv.ofInjective ρ hρinj).symm.toLinearMap w, ?_⟩
      ext A : 1
      simp [hρF, LinearEquiv.ofInjective_symm_apply]
    set Θ : (ι →₀ (ι →₀ Y) × Y) →ₗ[R] E := j' ∘ₗ ((Finsupp.mapRange.linearEquiv θ).trans
      ((Finsupp.curryLinearEquiv R).symm.trans (Finsupp.domLCongr eProd))).toLinearMap with hΘ
    have hΘinj : Function.Injective Θ := hj'inj.comp (LinearEquiv.injective _)
    obtain ⟨Ξ, hΞ⟩ := exists_injective_extend hE ρF hρFinj hρFess Θ hΘinj
    exact ⟨incl ∘ₗ Ξ ∘ₗ μ, hincl.comp (hΞ.comp hμinj)⟩
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨Ψ, hΨ⟩ := exists_injective_extend hY ρ hρinj hρess (Φ ∘ₗ θ.toLinearMap)
      (hΦ.comp θ.injective)
    exact ⟨Ψ ∘ₗ κ, hΨ.comp hκ⟩

/-- **The descent step** behind Goodearl 1973, Prop. 15 / Theorem 8.  In a prime, von Neumann
regular, left self-injective ring, if `f ∉ R h R` (`f`, `h ≠ 0` idempotents) then some index type
`ι` has `ι` copies of `R f` inside `R f` but not `ι` copies of `R h` inside `R h`. -/
theorem descent (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {f h : R} (hf : IsIdempotentElem f) (hh : IsIdempotentElem h) (h0 : h ≠ 0)
    (hfh : f ∉ twoSided h) :
    ∃ ι : Type u, Emb ι (Ideal.span {f}) ∧ ¬ Emb ι (Ideal.span {h}) := by
  classical
  have hcs : IsCSRing R := isCSRing_of_injective hinj
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  set Y : Ideal R := Ideal.span {h} with hY
  -- the candidate copies of `R h` inside `R f`
  set 𝒞 : Set (Ideal R) := {A | A ≤ Ideal.span {f} ∧
    ∃ ψ : Y →ₗ[R] R, Function.Injective ψ ∧ LinearMap.range ψ = A} with h𝒞
  obtain ⟨𝒜, h𝒜⟩ := zorn_subset {𝒜 : Set (Ideal R) | 𝒜 ⊆ 𝒞 ∧ sSupIndep 𝒜} (by
    intro c hcS hc
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun t ht => (hcS ht).1, ?_⟩,
      fun t ht => Set.subset_sUnion_of_mem ht⟩
    exact iSupIndep_sUnion_of_directed hc.directedOn fun t ht => (hcS ht).2)
  obtain ⟨h𝒜C, hind⟩ := h𝒜.prop
  choose ψ hψinj hψrange using fun A : 𝒜 => (h𝒜C A.property).2
  set D : Ideal R := sSup 𝒜 with hDdef
  have hDf : D ≤ Ideal.span {f} := sSup_le fun A hA => (h𝒜C hA).1
  -- the closure `R e` of `D`, normalised so that `e f = e = f e`
  obtain ⟨e₀, he₀, hess₀⟩ := exists_idem_isEssentialIn hcs D
  have he₀f : e₀ * f = e₀ := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp
    (le_span_of_isEssentialIn hns hess₀ hf hDf (Ideal.mem_span_singleton_self _))
  set e : R := f * e₀ with hedef
  have he : IsIdempotentElem e := by
    change f * e₀ * (f * e₀) = f * e₀
    rw [mul_assoc, ← mul_assoc e₀, he₀f, he₀.eq]
  have hef : e * f = e := by rw [hedef, mul_assoc, he₀f]
  have hfe : f * e = e := by rw [hedef, ← mul_assoc, hf.eq]
  have hspan : (Ideal.span {e} : Ideal R) = Ideal.span {e₀} := by
    refine le_antisymm (DartLean.BezoutKasch.span_le_span_of_mul_eq ?_) (DartLean.BezoutKasch.span_le_span_of_mul_eq ?_)
    · rw [hedef, mul_assoc, he₀.eq]
    · rw [hedef, ← mul_assoc, he₀f, he₀.eq]
  have hess : IsEssentialIn D (Ideal.span {e}) := hspan ▸ hess₀
  -- the complement `R g` of `R e` in `R f`
  set g : R := f - e with hgdef
  have hg : IsIdempotentElem g := by
    change (f - e) * (f - e) = f - e
    rw [mul_sub, sub_mul, sub_mul, hf.eq, hfe, hef, he.eq]; abel
  have hge : g * e = 0 := by rw [hgdef, sub_mul, hfe, he.eq, sub_self]
  have hgf : g * f = g := by rw [hgdef, sub_mul, hf.eq, hef]
  have hfeg : f = e + g := by rw [hgdef]; abel
  have hDT : D ≤ twoSided h := sSup_le fun A hA => by
    have := hψrange ⟨A, hA⟩
    simp only at this
    rw [← this]
    rintro _ ⟨z, rfl⟩
    exact map_mem_twoSided hreg (self_mem_twoSided h) _ z
  rcases comparable hreg hcs hns hprime hg hh with ⟨a, b, hga, hah, hbg, habg⟩ |
    ⟨a, b, hha, hag, hbh, habh⟩
  swap
  · -- `R h ≲ R g` contradicts the maximality of `𝒜`
    exfalso
    set ψ' : Y →ₗ[R] R := LinearMap.toSpanSingleton R R a ∘ₗ Y.subtype with hψ'
    have hψ'inj : Function.Injective ψ' := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      change (z : R) * a = 0 at hz
      have hzh : (z : R) * h = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mp z.property
      apply Subtype.ext
      change (z : R) = 0
      rw [← hzh, ← habh, ← mul_assoc, hz, zero_mul]
    have hA'g : LinearMap.range ψ' ≤ Ideal.span {g} := by
      rintro _ ⟨z, rfl⟩
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr (by
        change (z : R) * a * g = z * a
        rw [mul_assoc, hag])
    have hA'f : LinearMap.range ψ' ≤ Ideal.span {f} :=
      hA'g.trans (DartLean.BezoutKasch.span_le_span_of_mul_eq hgf)
    have hA'0 : LinearMap.range ψ' ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨ψ' ⟨h, Ideal.mem_span_singleton_self h⟩, LinearMap.mem_range_self _ _, ?_⟩
      change h * a ≠ 0
      rw [hha]
      rintro rfl
      exact h0 (by rw [← habh, zero_mul])
    have hdisj : Disjoint (LinearMap.range ψ') D :=
      ((disjoint_span_of_mul_eq_zero he hg hge).symm.mono hA'g hess.le)
    have hnot : LinearMap.range ψ' ∉ 𝒜 := fun hmem =>
      hA'0 (disjoint_self.mp (hdisj.mono_right (le_sSup hmem)))
    have hins : insert (LinearMap.range ψ') 𝒜 ∈
        {𝒜 : Set (Ideal R) | 𝒜 ⊆ 𝒞 ∧ sSupIndep 𝒜} :=
      ⟨Set.insert_subset ⟨hA'f, ψ', hψ'inj, rfl⟩ h𝒜C,
        sSupIndep_insert_of_disjoint hind hnot hdisj⟩
    exact hnot (h𝒜.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _))
  -- `R g ≲ R h`
  have hgT : g ∈ twoSided h := by
    rw [← habg]
    refine mem_twoSided_mul ?_ b
    rw [← hah]
    exact Submodule.smul_mem _ a (self_mem_twoSided h)
  by_cases hfin : 𝒜.Finite
  · -- finitely many copies: then `R e = D ⊆ R h R`, so `f = e + g ∈ R h R`
    exfalso
    have : Finite 𝒜 := hfin
    have hDfg : D.FG := by
      rw [hDdef, sSup_eq_iSup']
      refine Submodule.fg_iSup _ fun A => ?_
      rw [← hψrange A]
      have : LinearMap.range (ψ A) = Submodule.span R {ψ A ⟨h, Ideal.mem_span_singleton_self h⟩} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (by
          rintro _ rfl; exact LinearMap.mem_range_self _ _))
        rintro _ ⟨z, rfl⟩
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp z.property
        have hz : z = c • ⟨h, Ideal.mem_span_singleton_self h⟩ := Subtype.ext hc.symm
        rw [hz, map_smul]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      rw [this]
      exact Submodule.fg_span_singleton _
    obtain ⟨d, hd, hDd⟩ := exists_isIdempotentElem_span_eq_of_fg hreg D hDfg
    have hde : (Ideal.span {d} : Ideal R) = Ideal.span {e} :=
      span_eq_of_isEssentialIn hns hess hd hDd.le (hDd ▸ hess.le)
    have heD : e ∈ D := by rw [hDd, hde]; exact Ideal.mem_span_singleton_self _
    exact hfh (hfeg ▸ Submodule.add_mem _ (hDT heD) hgT)
  -- infinitely many copies
  have : Infinite 𝒜 := Set.infinite_coe_iff.mpr hfin
  -- the internal direct sum `j : ⊕_{A ∈ 𝒜} R h ≅ D`
  set j : (𝒜 →₀ Y) →ₗ[R] R := Finsupp.lsum ℕ ψ with hjdef
  have hmemA : ∀ (A : 𝒜) (z : Y), ψ A z ∈ (A : Ideal R) := fun A z =>
    hψrange A ▸ LinearMap.mem_range_self _ _
  have hj_mem : ∀ v, j v ∈ D := fun v => by
    rw [hjdef, Finsupp.lsum_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun A _ => le_sSup A.property (hmemA A _)
  have hj_inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    by_contra hv0
    obtain ⟨A, hA⟩ := Finsupp.ne_iff.mp hv0
    have hA' : v A ≠ 0 := by simpa using hA
    have hAsupp : A ∈ v.support := Finsupp.mem_support_iff.mpr hA'
    have hsplit : j v = ψ A (v A) + ∑ B ∈ v.support.erase A, ψ B (v B) := by
      rw [hjdef, Finsupp.lsum_apply, Finsupp.sum]
      exact (Finset.add_sum_erase _ _ hAsupp).symm
    have hmemS : ψ A (v A) ∈ sSup (𝒜 \ {(A : Ideal R)}) := by
      have : ψ A (v A) = -∑ B ∈ v.support.erase A, ψ B (v B) :=
        eq_neg_of_add_eq_zero_left (hsplit ▸ hv)
      rw [this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun B hB => ?_)
      have hBA : B ≠ A := Finset.ne_of_mem_erase hB
      exact le_sSup (show (B : Ideal R) ∈ 𝒜 \ {(A : Ideal R)} from
        ⟨B.property, fun hcon => hBA (Subtype.ext hcon)⟩) (hmemA B _)
    have h0' := Submodule.disjoint_def.mp (hind A.property) _ (hmemA A _) hmemS
    exact hA' (hψinj A (by rw [h0', map_zero]))
  have hDj : D ≤ LinearMap.range j := sSup_le fun A hA => by
    have := hψrange ⟨A, hA⟩
    simp only at this
    rw [← this]
    rintro _ ⟨z, rfl⟩
    exact ⟨Finsupp.single ⟨A, hA⟩ z, by simp [hjdef]⟩
  set E : Ideal R := Ideal.span {e} with hE
  set j' : (𝒜 →₀ Y) →ₗ[R] E := LinearMap.codRestrict E j fun v => hess.le (hj_mem v) with hj'def
  have hj'inj : Function.Injective j' := fun v w hvw => hj_inj (congrArg Subtype.val hvw)
  have hj'ess : IsEssential (LinearMap.range j') := by
    refine IsEssential.mono ?_ hess.isEssential_comap_subtype
    intro z hz
    obtain ⟨v, hv⟩ := hDj hz
    exact ⟨v, Subtype.ext hv⟩
  have hYinj : Module.Injective R Y := injective_of_isCompl hinj (IsIdempotentElem.isCompl_span_singleton_one_sub hh)
  have hEinj : Module.Injective R E := injective_of_isCompl hinj (IsIdempotentElem.isCompl_span_singleton_one_sub he)
  have hFinj : Module.Injective R (Ideal.span {f} : Ideal R) :=
    injective_of_isCompl hinj (IsIdempotentElem.isCompl_span_singleton_one_sub hf)
  -- `R f ↪ R e × R h`
  set κ : (Ideal.span {f} : Ideal R) →ₗ[R] E × Y :=
    (LinearMap.codRestrict E (LinearMap.toSpanSingleton R R e ∘ₗ (Ideal.span {f}).subtype)
      fun z => (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          smul_eq_mul]
        rw [mul_assoc, he.eq])).prod
    (LinearMap.codRestrict Y (LinearMap.toSpanSingleton R R a ∘ₗ (Ideal.span {f}).subtype)
      fun z => (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mpr (by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          smul_eq_mul]
        rw [mul_assoc, hah])) with hκdef
  have hκ : Function.Injective κ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have h1 : (z : R) * e = 0 := congrArg Subtype.val (congrArg Prod.fst hz)
    have h2 : (z : R) * a = 0 := congrArg Subtype.val (congrArg Prod.snd hz)
    have hzf : (z : R) * f = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp z.property
    apply Subtype.ext
    change (z : R) = 0
    have hfz : (z : R) * f = z * (e + g) := congrArg (fun t => (z : R) * t) hfeg
    rw [← hzf, hfz, mul_add, h1, ← habg, ← mul_assoc, h2, zero_mul, add_zero]
  obtain ⟨⟨φ, hφ⟩, hnot⟩ := copies_step hEinj hYinj j' hj'inj hj'ess κ hκ
    (Submodule.inclusion (DartLean.BezoutKasch.span_le_span_of_mul_eq hef : E ≤ Ideal.span {f}))
    (Submodule.inclusion_injective _)
  refine ⟨𝒜, ⟨φ, hφ⟩, fun ⟨Φ, hΦ⟩ => ?_⟩
  obtain ⟨χ, hχ⟩ := hnot ⟨Φ, hΦ⟩
  exact hfh (mem_twoSided_of_injective hFinj
    (fun φ m => map_mem_twoSided hreg (self_mem_twoSided h) φ m) χ hχ)

end Descent

/-! ### The minimal nonzero two-sided ideal, and primitivity -/

section Primitive

/-- The cardinals `c` such that `c` copies of `I` embed in `I`. -/
def copyCards (I : Ideal R) : Set Cardinal.{u} :=
  {c | ∃ ι : Type u, Cardinal.mk ι = c ∧ Emb ι I}

theorem emb_of_mk_eq {ι κ : Type u} {I : Ideal R} (h : Cardinal.mk ι = Cardinal.mk κ)
    (hι : Emb ι I) : Emb κ I := by
  obtain ⟨e⟩ := Cardinal.eq.mp h
  obtain ⟨φ, hφ⟩ := hι
  exact ⟨φ ∘ₗ (Finsupp.domLCongr e.symm).toLinearMap, hφ.comp (LinearEquiv.injective _)⟩

theorem copyCards_lower {I : Ideal R} {c d : Cardinal.{u}} (hcd : c ≤ d)
    (hd : d ∈ copyCards I) : c ∈ copyCards I := by
  obtain ⟨ι, rfl, φ, hφ⟩ := hd
  obtain ⟨p, hp⟩ := Cardinal.le_mk_iff_exists_set.mp hcd
  exact ⟨p, hp, φ ∘ₗ Finsupp.lmapDomain I R Subtype.val,
    hφ.comp (Finsupp.mapDomain_injective Subtype.val_injective)⟩

theorem le_mk_of_mem_copyCards {I : Ideal R} (hI : I ≠ ⊥) {c : Cardinal.{u}}
    (hc : c ∈ copyCards I) : c ≤ Cardinal.mk R := by
  obtain ⟨ι, rfl, φ, hφ⟩ := hc
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
  have hx : (⟨x, hxI⟩ : I) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  refine Cardinal.mk_le_of_injective (f := fun i => (φ (Finsupp.single i ⟨x, hxI⟩) : R)) ?_
  intro i k hik
  exact Finsupp.single_left_injective hx (hφ (Subtype.ext hik))

/-- The least cardinal `c` such that `c` copies of `I` do **not** embed in `I`. -/
noncomputable def bound (I : Ideal R) : Cardinal.{u} := sInf (copyCards I)ᶜ

theorem bound_notMem {I : Ideal R} (hI : I ≠ ⊥) : bound I ∉ copyCards I :=
  csInf_mem (s := (copyCards I)ᶜ) ⟨Order.succ (Cardinal.mk R), fun h =>
    (Order.lt_succ (Cardinal.mk R)).not_ge (le_mk_of_mem_copyCards hI h)⟩

theorem lt_bound {I : Ideal R} (hI : I ≠ ⊥) {c : Cardinal.{u}} (hc : c ∈ copyCards I) :
    c < bound I :=
  lt_of_not_ge fun h => bound_notMem hI (copyCards_lower h hc)

/-- **Goodearl 1973, Theorem 8 (the part needed for Corollary 16)**: a nonzero prime, von
Neumann regular, left self-injective ring has a nonzero element lying in every nonzero two-sided
ideal.  Take a nonzero `R x` minimising `bound`; if `x ∉ R r R` then `descent` produces a
smaller `bound`. -/
theorem exists_mem_twoSided [Nontrivial R] (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∃ x : R, x ≠ 0 ∧ ∀ r : R, r ≠ 0 → x ∈ twoSided r := by
  set S : Set Cardinal.{u} :=
    {c | ∃ x : R, IsIdempotentElem x ∧ x ≠ 0 ∧ bound (Ideal.span {x}) = c} with hS
  have hSne : S.Nonempty := ⟨_, 1, IsIdempotentElem.one, one_ne_zero, rfl⟩
  obtain ⟨x, hx, hx0, hxc⟩ := csInf_mem hSne
  refine ⟨x, hx0, fun r hr => ?_⟩
  by_contra hxr
  obtain ⟨k, hk, hrk, hkr, -⟩ := exists_isIdempotentElem_span_singleton_eq hreg r
  have hk0 : k ≠ 0 := by rintro rfl; exact hr (by rw [← hrk, mul_zero])
  have hkT : twoSided k ≤ twoSided r := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact mem_twoSided_mul (span_le_twoSided (self_mem_twoSided r) hkr) s
  obtain ⟨ι, hxι, hkι⟩ := descent hreg hinj hprime hx hk hk0 (fun h => hxr (hkT h))
  have hspan0 : ∀ y : R, y ≠ 0 → (Ideal.span {y} : Ideal R) ≠ ⊥ := fun y hy => by
    simpa [Ideal.span_singleton_eq_bot] using hy
  have h1 : Cardinal.mk ι < bound (Ideal.span {x}) := lt_bound (hspan0 x hx0) ⟨ι, rfl, hxι⟩
  have h2 : bound (Ideal.span {k}) ≤ Cardinal.mk ι :=
    csInf_le' fun ⟨ι', hι', hemb⟩ => hkι (emb_of_mk_eq hι' hemb)
  have h3 : sInf S ≤ bound (Ideal.span {k}) := csInf_le' ⟨k, hk, hk0, rfl⟩
  rw [← hxc] at h3
  exact (h1.trans_le (h3.trans h2)).false

/-- **Goodearl 1973, Corollary 16** (left-handed): a nontrivial prime, von Neumann regular, left
self-injective ring is left primitive.  The idempotent `e` generating the minimal nonzero
two-sided ideal's witness gives the proper left ideal `R (1 - e)`; a maximal left ideal above it
contains no nonzero two-sided ideal. -/
theorem P_74_left_of_prime [Nontrivial R] (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) : P_74.left R := by
  obtain ⟨x, hx0, hall⟩ := exists_mem_twoSided hreg hinj hprime
  obtain ⟨e, he, hxe, hex, -⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
  have he0 : e ≠ 0 := by rintro rfl; exact hx0 (by rw [← hxe, mul_zero])
  have hL : (Ideal.span {1 - e} : Ideal R) ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    apply he0
    calc e = (c * (1 - e)) * e := by rw [hc, one_mul]
      _ = 0 := by rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  obtain ⟨m, hm, hLm⟩ := Ideal.exists_le_maximal _ hL
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hm fun r hr => ?_
  by_contra hcon
  push Not at hcon
  have hTm : twoSided r ≤ m := Ideal.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hcon s)
  have hem : e ∈ m := hTm (span_le_twoSided (hall r hr) hex)
  have h1e : 1 - e ∈ m := hLm (Ideal.mem_span_singleton_self _)
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by simpa using m.add_mem h1e hem))

end Primitive

end GoodearlPrimitive

end DartLean
