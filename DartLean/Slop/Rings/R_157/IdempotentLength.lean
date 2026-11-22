module

public import DartLean.Slop.ChainConditions.CompositionLength

@[expose] public section

universe u v

namespace DartLean

/-! # Composition length of a finite module counted with an idempotent

For an idempotent `e ∈ R`, the fixed points `e M = {m | e m = m}` are *multiplicative* along
short exact sequences: `|e M| = |e N| · |e (M/N)|` (`M ↦ e M ≅ Hom(R e, M)` is exact).  Hence, if
every simple module `S` satisfies `|S| · |e S| = 4`, every finite module has
`|M| · |e M| = 4 ^ ℓ(M)`.

Typical use: `R / J(R) ≅ 𝔽₂ × M₂(𝔽₂)` (e.g. `𝔽₂[S₃]`, `𝔽₂[S₄]`) with `e` lifting the central
idempotent of the `𝔽₂` factor: the two simple modules are `𝔽₂` (`|S| = 2`, `e S = S`) and `𝔽₂²`
(`|S| = 4`, `e S = 0`). -/

section

variable {R : Type u} [Ring R]

/-- The fixed points of `e` on `M`. -/
def fixSub (e : R) (M : Type v) [AddCommGroup M] [Module R M] : AddSubgroup M where
  carrier := {m | e • m = m}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero e
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [smul_neg, ha]

theorem mem_fixSub {e : R} {M : Type v} [AddCommGroup M] [Module R M] {m : M} :
    m ∈ fixSub e M ↔ e • m = m := Iff.rfl

/-- **Multiplicativity of `|e M|`.** -/
theorem card_fixSub_eq_mul {e : R} (he : IsIdempotentElem e) {M : Type v} [AddCommGroup M]
    [Module R M] [Finite M] (N : Submodule R M) :
    Nat.card (fixSub e M) = Nat.card (fixSub e (M ⧸ N)) * Nat.card (fixSub e N) := by
  let f : fixSub e M →+ fixSub e (M ⧸ N) :=
    { toFun := fun m => ⟨Submodule.Quotient.mk m.val, by
        rw [mem_fixSub, ← Submodule.Quotient.mk_smul, m.property]⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective N q.val
    refine ⟨⟨e • m, by rw [mem_fixSub, smul_smul, he.eq]⟩, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (e • m) = q.val
    rw [Submodule.Quotient.mk_smul, hm, q.property]
  have hker : Nat.card f.ker = Nat.card (fixSub e N) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.val.val, ?_⟩, ?_⟩
        invFun := fun y => ⟨⟨y.val.val, by
            change e • (y.val : M) = y.val
            rw [← Submodule.coe_smul]
            exact congrArg Subtype.val y.property⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    · have := x.property
      rw [AddMonoidHom.mem_ker] at this
      have h2 := congrArg Subtype.val this
      exact (Submodule.Quotient.mk_eq_zero N).mp h2
    · exact Subtype.ext x.val.property
    · rw [AddMonoidHom.mem_ker]
      ext
      exact (Submodule.Quotient.mk_eq_zero N).mpr y.val.property
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv, hker]

/-- **Length by counting**: if every simple module has `|S| · |e S| = 4`, then every finite
module has `|M| · |e M| = 4 ^ ℓ(M)`. -/
theorem card_mul_card_fixSub_eq {e : R} (he : IsIdempotentElem e)
    (hS : ∀ (S : Type v) [AddCommGroup S] [Module R S], IsSimpleModule R S →
      Nat.card S * Nat.card (fixSub e S) = 4) :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M] [Finite M],
      Module.length R M = n → Nat.card M * Nat.card (fixSub e M) = 4 ^ n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ h
    have : Subsingleton M := (Module.length_eq_zero_iff (R := R)).mp (by simpa using h)
    have h1 : Nat.card M = 1 := Nat.card_unique
    have h2 : Nat.card (fixSub e M) = 1 := by
      have : Subsingleton (fixSub e M) := inferInstance
      exact Nat.card_unique
    rw [h1, h2]; rfl
  | succ n ih =>
    intro M _ _ _ h
    rcases subsingleton_or_nontrivial M with hM | hM
    · exfalso
      have := (Module.length_eq_zero_iff (R := R) (M := M)).mpr hM
      rw [this] at h
      exact absurd h (by norm_cast)
    · obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left
        (bot_ne_top)
      have hsimple : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
      have hlen : Module.length R M = Module.length R N + 1 := by
        rw [length_eq_add_submodule N, Module.length_eq_one_iff.mpr hsimple]
      have hN' : Module.length R N = n := by
        rw [hlen] at h
        have hne : Module.length R N ≠ ⊤ := by
          intro ht; rw [ht, top_add] at h; exact ENat.top_ne_natCast _ h
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        rw [← hm] at h ⊢
        have : m + 1 = n + 1 := by exact_mod_cast h
        exact_mod_cast (by omega : m = n)
      have hcard := Submodule.card_eq_card_quotient_mul_card N
      have hfix := card_fixSub_eq_mul he N
      have h1 := ih N hN'
      have h2 := hS (M ⧸ N) hsimple
      calc Nat.card M * Nat.card (fixSub e M)
          = (Nat.card (M ⧸ N) * Nat.card (fixSub e (M ⧸ N))) *
              (Nat.card N * Nat.card (fixSub e N)) := by rw [hcard, hfix]; ring
        _ = 4 * 4 ^ n := by rw [h1, h2]
        _ = 4 ^ (n + 1) := by ring

/-- **Composition length from cardinalities.** -/
theorem length_eq_of_card_mul_card_fixSub {e : R} (he : IsIdempotentElem e)
    (hS : ∀ (S : Type u) [AddCommGroup S] [Module R S], IsSimpleModule R S →
      Nat.card S * Nat.card (fixSub e S) = 4)
    {M : Type u} [AddCommGroup M] [Module R M] [Finite M] [IsArtinian R M] [IsNoetherian R M]
    {n : ℕ} (hcard : Nat.card M * Nat.card (fixSub e M) = 4 ^ n) : Module.length R M = n := by
  have hfin : Module.length R M ≠ ⊤ := Module.length_ne_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  have := card_mul_card_fixSub_eq he hS m M hm.symm
  rw [hcard] at this
  rw [← hm, (Nat.pow_right_injective (le_refl 2) (by simpa [← pow_mul] using this) : n = m)]

end

end DartLean
