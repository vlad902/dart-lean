module

public import DartLean.Slop.NewMetaProperties.Def
public import DartLean.Slop.NewMetaProperties.ProdHelpers
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import Mathlib.Algebra.Torsor.Defs

@[expose] public section

universe u

namespace DartLean

/-! # `MP_100003`: two factors lacking the property give a product lacking it -/

open ProdRing

/-- **`MP_100003 P_44`**: if `A` and `B` both lack IBN, so does `A × B`.  From `Aⁿ ≅ Aⁿ⁺ᵈ` and
`Bⁿ' ≅ Bⁿ'⁺ᵈ'`, both factors satisfy `Rᴺ ≅ Rᴺ⁺ᴰ` with `N = n + n'`, `D = d d'`, and free modules
over `A × B` split componentwise. -/
theorem MP_100003_P_44 : MP_100003.{u} P_44 := by
  intro A B _ _ h
  have h' : InvariantBasisNumber (A × B) := h
  by_contra hc
  rw [not_or] at hc
  obtain ⟨nA, dA, hdA, ⟨eA⟩⟩ := exists_finEquiv_of_not_ibn (R := A) hc.1
  obtain ⟨nB, dB, hdB, ⟨eB⟩⟩ := exists_finEquiv_of_not_ibn (R := B) hc.2
  obtain ⟨fA⟩ := finEquiv_iter eA nB dB
  obtain ⟨fB⟩ := finEquiv_cast (n' := nA + nB) (m' := nA + nB + dB * dA) (by ring) (by ring)
    (finEquiv_iter eB nA dA)
  have := h'.eq_of_fin_equiv (piProdLinearEquiv fA fB)
  have : dB * dA ≠ 0 := mul_ne_zero hdB hdA
  omega

/-- **`MP_100003 P_142`**: if `A × B` is J-0 then so is `A` or `B`.  The product is commutative,
hence so are the factors; `Spec (A × B) = Spec A ⊔ Spec B` with clopen pieces whose stalks agree
with the factors', so a nonempty open set of regular points of `Spec (A × B)` meets one piece in a
nonempty open set of regular points of that factor. -/
theorem MP_100003_P_142 : MP_100003.{u} P_142 := by
  intro A B _ _ h
  obtain ⟨hc, U, hUopen, ⟨p, hp⟩, hUsub⟩ := h
  have hcA := isMulCommutative_fst hc
  have hcB := isMulCommutative_snd hc
  let _ : CommRing A := IsMulCommutative.instCommRing
  let _ : CommRing B := IsMulCommutative.instCommRing
  have hidA : IsIdempotentElem ((1, 0) : A × B) := by simp [IsIdempotentElem]
  have hidB : IsIdempotentElem ((0, 1) : A × B) := by simp [IsIdempotentElem]
  have hkerA : RingHom.ker (RingHom.fst A B) = Ideal.span {1 - ((1, 0) : A × B)} := by
    ext ⟨x, y⟩
    simp only [RingHom.mem_ker, RingHom.coe_fst, Ideal.mem_span_singleton']
    constructor
    · rintro rfl
      exact ⟨(0, y), by simp [Prod.ext_iff]⟩
    · rintro ⟨c, hc⟩
      simpa using (congrArg Prod.fst hc).symm
  have hkerB : RingHom.ker (RingHom.snd A B) = Ideal.span {1 - ((0, 1) : A × B)} := by
    ext ⟨x, y⟩
    simp only [RingHom.mem_ker, RingHom.coe_snd, Ideal.mem_span_singleton']
    constructor
    · rintro rfl
      exact ⟨(x, 0), by simp [Prod.ext_iff]⟩
    · rintro ⟨c, hc⟩
      simpa using (congrArg Prod.snd hc).symm
  obtain ⟨q, rfl⟩ := (PrimeSpectrum.primeSpectrumProd A B).symm.surjective p
  rcases q with q | q
  · rw [PrimeSpectrum.primeSpectrumProd_symm_inl] at hp
    exact Or.inl ⟨hcA, exists_regular_open_of_idem Prod.fst_surjective hidA hkerA hUopen hUsub hp⟩
  · rw [PrimeSpectrum.primeSpectrumProd_symm_inr] at hp
    exact Or.inr ⟨hcB, exists_regular_open_of_idem Prod.snd_surjective hidB hkerB hUopen hUsub hp⟩

/-- **`MP_100003 P_100`** (nonzero left socle): `soc (A × B) = soc A × soc B`, which is zero when
both factors have zero socle. -/
theorem MP_100003_P_100 : MP_100003.{u} P_100 := by
  intro A B _ _ h
  change Ring.socle (A × B) ≠ ⊥ at h
  change Ring.socle A ≠ ⊥ ∨ Ring.socle B ≠ ⊥
  rw [socle_prod, Ne, Ideal.prod_eq_bot_iff, not_and_or] at h
  exact h

/-- **`MP_100003 P_98`** (simple left socle): `soc (A × B) = soc A × soc B` is an atom of the
lattice of left ideals of `A × B` `≃o` (left ideals of `A`) × (left ideals of `B`), so one
coordinate is an atom (and the other is `⊥`). -/
theorem MP_100003_P_98 : MP_100003.{u} P_98 := by
  intro A B _ _ h
  change IsSimpleModule (A × B) (Ring.socle (A × B)) at h
  change IsSimpleModule A (Ring.socle A) ∨ IsSimpleModule B (Ring.socle B)
  rw [isSimpleModule_iff_isAtom] at h
  rw [isSimpleModule_iff_isAtom, isSimpleModule_iff_isAtom]
  rw [socle_prod, ← Ideal.idealProdEquiv_symm_apply, Ideal.idealProdEquiv.symm.isAtom_iff] at h
  rcases isAtom_prod_cases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

end DartLean
