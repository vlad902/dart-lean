module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Socle.SocleAtom
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Annihilators.McCoyMinimalIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_102195` — subdirectly irreducible ∧ left nonsingular ∧ nonzero left socle ⟹ essential left
socle

**Statement** (`T_102195/LOG.yaml`, side codes `0:178 ∧ 2:73 ∧ 2:100 ⟹ 2:101`): *in a subdirectly
irreducible left nonsingular ring a nonzero left socle is essential on the left*.

**Proof.**  Let `S = Soc(_R R)` and `T = r(S) = {x | ∀ s ∈ S, s * x = 0}`.  Since `S` is
two-sided, `T` is a two-sided ideal.  We first show `T ⊓ S = ⊥`.  Otherwise, since `T ⊓ S` is a
nonzero left ideal inside the socle, `SocleAtom.exists_isAtom_le_of_le_socle` gives a minimal left
ideal `L ≤ T ⊓ S`.  In a left nonsingular ring every minimal left ideal admits a nonzero
idempotent `e` with `R e` minimal and `e * y = y` for some `0 ≠ y ∈ L`
(`McCoyMinIdem.exists_idem_of_isLeftNonsingular`).  Then `e ∈ R e ≤ S`, while `y ∈ L ≤ T`, so
`e * y = 0`, contradicting `e * y = y ≠ 0`.  Thus `T ⊓ S = ⊥`.

Let `H` be the monolith (`P_178`).  If `T ≠ ⊥`, then `H ≤ T` and `H ≤ S` (since `S ≠ ⊥`), so
`H ≤ T ⊓ S = ⊥`, contradicting `H ≠ ⊥`.  Hence `T = ⊥`.  Finally, for any nonzero left ideal `K`
pick `0 ≠ x ∈ K`.  Since `T = ⊥`, some `s ∈ S` has `s * x ≠ 0`; then
`s * x ∈ S ⊓ K`, so `S` is essential.

No published source is known; the proof is this project's own.
-/

namespace SIEssentialSocle

variable {R : Type u} [Ring R]

/-- The right annihilator of a two-sided left ideal is a two-sided ideal. -/
private theorem rightAnnihilatorIdeal_twoSided (I : Ideal R) [I.IsTwoSided] :
    (rightAnnihilatorIdeal I).IsTwoSided :=
  ⟨fun b hx j hj => by rw [← mul_assoc, hx j hj, zero_mul]⟩

/-- **Core of `T_102195`**: a left nonsingular subdirectly irreducible ring with nonzero left
socle has essential left socle. -/
theorem isEssential_socle (h73 : IsLeftNonsingular R) (h100 : P_100.left R)
    (h178 : P_178 R) : IsEssential (Ring.socle R) := by
  classical
  change Ring.socle R ≠ ⊥ at h100
  obtain ⟨H, hHne, hHmin⟩ := h178
  set S := Ring.socle R with hSdef
  have hS100 : S ≠ ⊥ := by
    rw [hSdef]
    exact h100
  have : S.IsTwoSided := socle_isTwoSided R
  have hT_two : (rightAnnihilatorIdeal S).IsTwoSided :=
    rightAnnihilatorIdeal_twoSided S
  have : (rightAnnihilatorIdeal S).IsTwoSided := hT_two
  -- `r(S) ⊓ S = ⊥`
  have hinf : rightAnnihilatorIdeal S ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    have hKne : (rightAnnihilatorIdeal S ⊓ S) ≠ ⊥ := by
      intro hbot
      have hx' : x ∈ (⊥ : Ideal R) := hbot ▸ hx
      rw [Submodule.mem_bot] at hx'
      exact hx0 hx'
    obtain ⟨L, hL, hLK⟩ := SocleAtom.exists_isAtom_le_of_le_socle
      (inf_le_right.trans (le_of_eq hSdef)) hKne
    obtain ⟨e, _, heAtom, y, hyL, hy0, hey⟩ :=
      McCoyMinIdem.exists_idem_of_isLeftNonsingular h73 hL
    have heS : e ∈ S := by
      have hle : (Ideal.span ({e} : Set R)) ≤ Ring.socle R :=
        TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr heAtom)
      exact hSdef ▸ hle (Ideal.mem_span_singleton_self e)
    have hyT : y ∈ rightAnnihilatorIdeal S := (hLK hyL).1
    have hzero : e * y = 0 := (mem_rightAnnihilatorIdeal.mp hyT) e heS
    rw [hey] at hzero
    exact hy0 hzero
  -- `r(S) = ⊥` by subdirect irreducibility
  have hTbot : rightAnnihilatorIdeal S = ⊥ := by
    by_contra hTne
    let T : TwoSidedIdeal R := (rightAnnihilatorIdeal S).toTwoSided
    have hT_ne : T ≠ ⊥ := by
      intro h
      apply hTne
      have h' : T.asIdeal = ⊥ := by
        simpa using congrArg TwoSidedIdeal.asIdeal h
      simpa [T] using h'
    have hS_to_ne : S.toTwoSided ≠ ⊥ := by
      intro h
      apply hS100
      have h' : S.toTwoSided.asIdeal = ⊥ := by
        simpa using congrArg TwoSidedIdeal.asIdeal h
      simpa using h'
    have hHsS : (H : Set R) ⊆ (S : Set R) := fun x hx => by
      have hx' : x ∈ S.toTwoSided := hHmin S.toTwoSided hS_to_ne hx
      exact Ideal.mem_toTwoSided.mp hx'
    have hHsT : (H : Set R) ⊆ (rightAnnihilatorIdeal S : Set R) := fun x hx => by
      have hx' : x ∈ T := hHmin T hT_ne hx
      have hx'' : x ∈ T.asIdeal := TwoSidedIdeal.mem_asIdeal.mpr hx'
      simpa [T] using hx''
    have hHle : H ≤ (⊥ : TwoSidedIdeal R) := by
      intro x hx
      rw [TwoSidedIdeal.mem_bot]
      have hxS := hHsS hx
      have hxT := hHsT hx
      have hxin : x ∈ rightAnnihilatorIdeal S ⊓ S := ⟨hxT, hxS⟩
      rw [hinf, Submodule.mem_bot] at hxin
      exact hxin
    exact hHne (le_antisymm hHle bot_le)
  -- Essentiality: every nonzero left ideal meets `S`.
  intro K hK hbot
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hxT : x ∉ rightAnnihilatorIdeal S := by
    rw [hTbot]
    intro h
    rw [Submodule.mem_bot] at h
    exact hx0 h
  have hnot : ¬ (∀ s ∈ S, s * x = 0) := fun h => hxT (mem_rightAnnihilatorIdeal.mpr h)
  push Not at hnot
  obtain ⟨s, hsS, hsx⟩ := hnot
  have hmemS : s * x ∈ S := S.mul_mem_right x hsS
  have hmemK : s * x ∈ K := by simpa [smul_eq_mul] using K.smul_mem s hxK
  have hmem : s * x ∈ S ⊓ K := ⟨hmemS, hmemK⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hsx hmem

end SIEssentialSocle

variable {R : Type u} [Ring R]

/-- **T_102195** (matching `T_102195/LOG.yaml`, side codes `0:178 ∧ 2:73 ∧ 2:100 ⟹ 2:101`):
*subdirectly irreducible ∧ left nonsingular ∧ nonzero left socle ⟹ essential left socle.* -/
@[dart_ring_theorem]
theorem T_102195 : P_73.left R ∧ P_100.left R ∧ P_178 R → P_101.left R :=
  fun ⟨h73, h100, h178⟩ => SIEssentialSocle.isEssential_socle h73 h100 h178

end DartLean
