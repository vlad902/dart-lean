module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.RingProperties.P_104.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101882` — duo ∧ distributive ⟹ mininjective

**Citation** (`T_101882/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), p. 559, Theorem 2.12 ((2) ⟹ (1) with `A = 0`), using Theorem 2.10.

Proof (left-handed): let `f : K → R` with `K = Rt` a minimal left ideal, `k = f t ≠ 0`. Then `f` is
injective and `Rk` is a minimal left ideal.  If `Rk ≠ K` the "diagonal" `D = {x + f x}` satisfies
`D ⊓ (K ⊔ Rk) = D` but `D ⊓ K = D ⊓ Rk = 0`, contradicting distributivity.  So `k ∈ Rt ⊆ tR`
(right duo), `k = t c`, and `f x = x c` on `K`.  Only right duo and left distributive are used
(the row's left duo is the mirror of this right duo). -/

variable {R : Type u} [Ring R]

/-- **T_101882, left-handed form**: right duo ∧ left distributive ⟹ left mininjective. -/
theorem T_101882_left (hduo : P_84.right R) (hd : P_104.left R) : P_179.left R := by
  rw [MinInjKasch.P_179_left_iff_exists_mul]
  intro K hK f
  have hd' : ∀ I J L : Ideal R, I ⊓ (J ⊔ L) = I ⊓ J ⊔ I ⊓ L := hd
  have hKa : IsAtom K := isSimpleModule_iff_isAtom.mp hK
  rcases LinearMap.injective_or_eq_zero f with hinj | h0
  swap
  · exact ⟨0, fun x hx => by simp [h0]⟩
  obtain ⟨t, htK, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKa.1
  set k : R := f ⟨t, htK⟩ with hk
  have hk0 : k ≠ 0 := fun h =>
    ht0 (congrArg Subtype.val (hinj (h.trans (map_zero f).symm)))
  have hK'a : IsAtom (LinearMap.range f) :=
    isSimpleModule_iff_isAtom.mp
      ((LinearEquiv.ofInjective f hinj).isSimpleModule_iff.mp hK)
  have hkK' : k ∈ LinearMap.range f := ⟨_, rfl⟩
  have hkK : k ∈ K := by
    by_contra hkK
    have hne : K ≠ LinearMap.range f := fun h => hkK (h ▸ hkK')
    have hbot : K ⊓ LinearMap.range f = ⊥ := hKa.inf_eq_bot_of_ne hK'a hne
    have hmem : ∀ y ∈ K, y ∈ LinearMap.range f → y = 0 := fun y h1 h2 => by
      have : y ∈ K ⊓ LinearMap.range f := ⟨h1, h2⟩
      rw [hbot] at this
      simpa using this
    set D : Ideal R := LinearMap.range (K.subtype + f) with hD
    have hDmem : ∀ y ∈ D, ∃ x : K, y = x + f x := fun y ⟨x, hx⟩ => ⟨x, hx.symm⟩
    have h1 : D ⊓ K = ⊥ := by
      refine eq_bot_iff.2 fun y ⟨hyD, hyK⟩ => ?_
      obtain ⟨x, rfl⟩ := hDmem y hyD
      have hfx : f x = 0 := hmem _ (by simpa using K.sub_mem hyK x.property) ⟨x, rfl⟩
      have : x = 0 := hinj (hfx.trans (map_zero f).symm)
      simp [this]
    have h2 : D ⊓ LinearMap.range f = ⊥ := by
      refine eq_bot_iff.2 fun y ⟨hyD, hyK⟩ => ?_
      obtain ⟨x, rfl⟩ := hDmem y hyD
      have hx0 : (x : R) = 0 := hmem _ x.property (by
        simpa using Submodule.sub_mem _ hyK ⟨x, rfl⟩)
      have : x = 0 := Subtype.ext hx0
      simp [this]
    have hDt : (t : R) + k ∈ D := ⟨⟨t, htK⟩, rfl⟩
    have hsum : (t : R) + k ∈ D ⊓ (K ⊔ LinearMap.range f) :=
      ⟨hDt, Submodule.add_mem_sup htK hkK'⟩
    rw [hd', h1, h2, bot_sup_eq] at hsum
    have htk : t = -k := eq_neg_of_add_eq_zero_left (by simpa using hsum)
    exact ht0 (hmem t htK (htk ▸ (LinearMap.range f).neg_mem hkK'))
  have hKspan : K = Ideal.span {t} := SimpleInjectiveRules.eq_span_of_isAtom hKa htK ht0
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hKspan ▸ hkK)
  obtain ⟨c, hc⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo s t
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hKspan ▸ hx)
  have : (⟨r * t, hx⟩ : K) = r • (⟨t, htK⟩ : K) := rfl
  rw [this, map_smul, smul_eq_mul, mul_assoc, ← hc, hs]

/-- **T_101882** (`2:84 ∧ 3:104 ⟹ 3:179`): left duo ∧ right distributive ⟹ right mininjective. -/
@[dart_ring_theorem]
theorem T_101882 : P_84.left R ∧ P_104.right R → P_179.right R := fun ⟨h84, h104⟩ =>
  T_101882_left (R := Rᵐᵒᵖ) ((RingProperty.left_iff_right_op R).mp h84) h104

end DartLean
